/**
 * SBP 4/8/16/32-bit Pure-Integer WebGPU Host Runner (sbp_webgpu.js)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Zero dependencies. Compiles sdk/wgsl/sbp.wgsl (100% pure u32/i32, zero IEEE floats)
 * via WebGPU (`navigator.gpu`) and dispatches batched SBP compute kernels.
 */

import { P06_SCALES, CSD_LADDERS } from "../p06_csd_tables.js";

export const PRESETS = Object.freeze({ SBP4: 0, SBP8: 1, SBP16: 2, SBP32: 3 });
export { P06_SCALES, CSD_LADDERS };

export async function createSbpGpu(wgslSourceOrUrl = new URL("./sbp.wgsl", import.meta.url)) {
  if (typeof navigator === "undefined" || !navigator.gpu) {
    throw new Error("WebGPU (navigator.gpu) is not available in this environment");
  }
  const adapter = await navigator.gpu.requestAdapter();
  if (!adapter) throw new Error("No WebGPU adapter found");
  const device = await adapter.requestDevice();

  let code;
  if (typeof wgslSourceOrUrl === "string" && wgslSourceOrUrl.includes("@compute")) {
    code = wgslSourceOrUrl;
  } else {
    const res = await fetch(wgslSourceOrUrl);
    if (!res.ok) throw new Error(`Failed to fetch WGSL shader: ${res.status}`);
    code = await res.text();
  }

  const module = device.createShaderModule({ code });
  const pipelines = new Map();
  const getPipeline = (entryPoint) => {
    if (!pipelines.has(entryPoint)) {
      pipelines.set(entryPoint, device.createComputePipeline({
        layout: "auto",
        compute: { module, entryPoint },
      }));
    }
    return pipelines.get(entryPoint);
  };

  async function readBack(buf, count) {
    await buf.mapAsync(GPUMapMode.READ);
    const out = new Uint32Array(buf.getMappedRange().slice(0, count * 4));
    buf.unmap();
    return out;
  }

  async function dispatch(entryPoint, preset, a, b, arg0 = 0, arg1 = 0, arg2 = 0, withScaleFactors = false) {
    const count = a.length;
    const byteLen = Math.max(4, count * 4);
    const paramsData = new Uint32Array([count, preset, arg0, arg1, arg2, 0, 0, 0]);
    const paramBuf = device.createBuffer({ size: paramsData.byteLength, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
    const aBuf = device.createBuffer({ size: byteLen, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
    const bBuf = device.createBuffer({ size: byteLen, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
    const outWBuf = device.createBuffer({ size: byteLen, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC });
    const outSfBuf = withScaleFactors
      ? device.createBuffer({ size: byteLen, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC })
      : null;
    const readWBuf = device.createBuffer({ size: byteLen, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
    const readSfBuf = withScaleFactors
      ? device.createBuffer({ size: byteLen, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST })
      : null;

    try {
      device.queue.writeBuffer(paramBuf, 0, paramsData);
      device.queue.writeBuffer(aBuf, 0, a);
      device.queue.writeBuffer(bBuf, 0, b ?? new Uint32Array(count));

      const pipeline = getPipeline(entryPoint);
      const entries = [
        { binding: 0, resource: { buffer: paramBuf } },
        { binding: 1, resource: { buffer: aBuf } },
        { binding: 2, resource: { buffer: bBuf } },
        { binding: 3, resource: { buffer: outWBuf } },
      ];
      if (outSfBuf) entries.push({ binding: 4, resource: { buffer: outSfBuf } });
      const bindGroup = device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries,
      });

      const encoder = device.createCommandEncoder();
      const pass = encoder.beginComputePass();
      pass.setPipeline(pipeline);
      pass.setBindGroup(0, bindGroup);
      pass.dispatchWorkgroups(Math.ceil(count / 64));
      pass.end();
      encoder.copyBufferToBuffer(outWBuf, 0, readWBuf, 0, byteLen);
      if (readSfBuf) encoder.copyBufferToBuffer(outSfBuf, 0, readSfBuf, 0, byteLen);
      device.queue.submit([encoder.finish()]);

      const words = await readBack(readWBuf, count);
      const scaleFactors = readSfBuf ? await readBack(readSfBuf, count) : undefined;
      return scaleFactors ? { words, scaleFactors } : { words };
    } finally {
      for (const buf of [paramBuf, aBuf, bBuf, outWBuf, outSfBuf, readWBuf, readSfBuf]) {
        if (buf) buf.destroy();
      }
    }
  }

  return Object.freeze({
    device,
    module,
    PRESETS,
    P06_SCALES,
    CSD_LADDERS,
    lineAddMod: (m, mask, a, b) => dispatch("k_line_add_mod", 0, a, b, m, mask),
    lineSubMod: (m, mask, a, b) => dispatch("k_line_sub_mod", 0, a, b, m, mask),
    unitMulSat: (preset, a, b, inv = 0) => dispatch("k_unit_mul_sat", preset, a, b, inv ? 1 : 0),
    unitMul: (preset, a, b) => dispatch("k_unit_mul", preset, a, b, 0, 0, 0, true),
    logOffsetAddSat: (preset, a, b) => dispatch("k_log_offset_add_sat", preset, a, b),
    logOffsetAdd: (preset, a, b) => dispatch("k_log_offset_add", preset, a, b, 0, 0, 0, true),
    polarMul: (wr, wt, a, b) => dispatch("k_polar_mul", 0, a, b, wr, wt),
    csdRebase: (preset, mirror, ladderId, a) => dispatch("k_csd_rebase", preset, a, null, mirror, ladderId),
    p06Rebase: (preset, mirror, scaleId, a) => dispatch("k_p06_rebase", preset, a, null, mirror, scaleId),
    n01QuarterShift: (preset, a) => dispatch("k_n01_quarter_shift", preset, a, null),
    n08SentAdd: (a, b) => dispatch("k_n08_sent_add", 0, a, b),
    n08SentMul: (a, b) => dispatch("k_n08_sent_mul", 0, a, b),
    n09RadialDecay: (preset, a, sn, sd) => dispatch("k_n09_radial_decay", preset, a, null, sn >>> 0, sd >>> 0, 0, true),
    n10PhaseOscPolar: (preset, rhoDisp, sn, tn) => dispatch("k_n10_phase_osc_polar", preset, rhoDisp, sn, tn >>> 0, 0, 0, true),
    n12Qleg: (preset, pWord, a) => dispatch("k_n12_qleg", preset, a, null, pWord >>> 0),
    n13Srem: (preset, a, b) => dispatch("k_n13_srem", preset, a, b),
    n16Radical: (preset, a) => dispatch("k_n16_radical", preset, a, null),
    n21EisensteinNorm: (preset, a, b) => dispatch("k_n21_eisenstein_norm", preset, a, b),
    n22WalshChar: (preset, k, x) => dispatch("k_n22_walsh_char", preset, k, x),
    n30AgmGeo: (preset, a, b) => dispatch("k_n30_agm_geo", preset, a, b),
    n25RayNorm2Word: (preset, lr, li) => dispatch("k_n25_ray_norm2_word", preset, lr, li, 0, 0, 0, true),
    n32DualReadingWord: (preset, st, tg) => dispatch("k_n32_dual_reading_word", preset, st, tg, 0, 0, 0, true),
    n32GeoReadingWord: (preset, st, tg) => dispatch("k_n32_geo_reading_word", preset, st, tg, 0, 0, 0, true),
    destroy: () => device.destroy(),
  });
}
