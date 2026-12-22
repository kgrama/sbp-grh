#!/usr/bin/env node
/**
 * Canonical codegen for narrowed P06 scales (24) & P07/P08 CSD shift-add ladders (22, 242 taps).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Reads the canonical Rocq definitions in engine/P06_ScaleNumerators.v,
 * engine/P07_CsdLadder.v, and engine/P08_CsdLadderTable.v, then generates:
 *   - sdk/wasm/sbp_wasm_tables.h   (C11 tables for freestanding wasm32)
 *   - sdk/wgsl/sbp.wgsl            (WGSL const arrays between BEGIN/END markers)
 *   - sdk/p06_csd_tables.js        (shared JS enum/name constants for WASM & WebGPU)
 *
 * Usage:
 *   node sdk/gen_tables.mjs          # regenerate all targets
 *   node sdk/gen_tables.mjs --check  # verify all targets are up to date (exit 1 on drift)
 */
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(__dirname, "..");

export const P06_SPECS = Object.freeze([
  ["E2PHI", "t128_e2phi"],
  ["PHI2E", "t128_phi2e"],
  ["E_TO_BASE2", "s128_e_to_base2"],
  ["BASE2_TO_E", "s128_base2_to_e"],
  ["SILVER_TO_BASE2", "t128_silver_to_base2"],
  ["BASE2_TO_SILVER", "t128_base2_to_silver"],
  ["BASE10_TO_BASE2", "t128_base10_to_base2"],
  ["BASE2_TO_BASE10", "t128_base2_to_base10"],
  ["E2TRIB", "t128_e2trib"],
  ["TRIB2E", "t128_trib2e"],
  ["PI", "t128_pi"],
  ["PLASTIC_TO_SILVER", "t128_plastic_to_silver"],
  ["SILVER_TO_PLASTIC", "t128_silver_to_plastic"],
  ["PHI2SILVER", "t128_phi2silver"],
  ["SILVER2PHI", "t128_silver2phi"],
  ["SILVER_TO_BASE10", "t128_silver_to_base10"],
  ["BASE10_TO_SILVER", "t128_base10_to_silver"],
  ["SILVER_TO_LIGHTMS", "t128_silver_to_lightms"],
  ["LIGHTMS_TO_SILVER", "t128_lightms_to_silver"],
  ["SILVER_TO_AVOGADRO", "t128_silver_to_avogadro"],
  ["AVOGADRO_TO_SILVER", "t128_avogadro_to_silver"],
  ["AVOGADRO", "t128_avogadro"],
  ["S2I", "t128_s2i"],
  ["I2S", "t128_i2s"],
]);

export const CSD_SPECS = Object.freeze([
  ["E2PHI", "e2phi_taps"],
  ["PHI2E", "phi2e_taps"],
  ["SILVER_TO_BASE2", "silver_to_base2_taps"],
  ["BASE2_TO_SILVER", "base2_to_silver_taps"],
  ["BASE10_TO_BASE2", "base10_to_base2_taps"],
  ["BASE2_TO_BASE10", "base2_to_base10_taps"],
  ["E2TRIB", "e2trib_taps"],
  ["TRIB2E", "trib2e_taps"],
  ["PI", "pi_taps"],
  ["PLASTIC_TO_SILVER", "plastic_to_silver_taps"],
  ["SILVER_TO_PLASTIC", "silver_to_plastic_taps"],
  ["PHI2SILVER", "phi2silver_taps"],
  ["SILVER2PHI", "silver2phi_taps"],
  ["SILVER_TO_BASE10", "silver_to_base10_taps"],
  ["BASE10_TO_SILVER", "base10_to_silver_taps"],
  ["SILVER_TO_LIGHTMS", "silver_to_lightms_taps"],
  ["LIGHTMS_TO_SILVER", "lightms_to_silver_taps"],
  ["SILVER_TO_AVOGADRO", "silver_to_avogadro_taps"],
  ["AVOGADRO_TO_SILVER", "avogadro_to_silver_taps"],
  ["AVOGADRO", "avogadro_taps"],
  ["S2I", "s2i_taps"],
  ["I2S", "i2s_taps"],
]);

export function loadCanonicalTables() {
  const p06Src = fs.readFileSync(path.join(root, "engine/P06_ScaleNumerators.v"), "utf8");
  const tapSources = [
    fs.readFileSync(path.join(root, "engine/P07_CsdLadder.v"), "utf8"),
    fs.readFileSync(path.join(root, "engine/P08_CsdLadderTable.v"), "utf8"),
  ];

  const p06Defs = Object.fromEntries(
    [...p06Src.matchAll(/Definition\s+((?:t128|s128)_\w+)\s*:\s*Z\s*:=\s*(\d+)\./g)].map((m) => [m[1], BigInt(m[2])])
  );
  const p06Int = [];
  const p06Frac32 = [];
  for (const [, rocqName] of P06_SPECS) {
    const n128 = p06Defs[rocqName];
    if (n128 === undefined) throw new Error(`Missing Rocq P06 definition: ${rocqName}`);
    p06Int.push(Number(n128 >> 128n));
    p06Frac32.push(Number((n128 >> 96n) & 0xFFFFFFFFn) >>> 0);
  }

  const tapDefs = {};
  for (const txt of tapSources) {
    for (const m of txt.matchAll(/Definition\s+(\w+_taps)\s*:\s*list tap\s*:=\s*\[(.*?)\]\./gs)) {
      tapDefs[m[1]] = [...m[2].matchAll(/\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)/g)]
        .map((p) => [Number(p[1]), Number(p[2])])
        .filter(([sh]) => sh <= 32);
    }
  }

  const csdTaps = [];
  const csdMeta = [];
  for (const [, rocqName] of CSD_SPECS) {
    const taps = tapDefs[rocqName];
    if (!taps) throw new Error(`Missing Rocq CSD definition: ${rocqName}`);
    csdMeta.push([csdTaps.length, taps.length]);
    for (const tap of taps) csdTaps.push(tap);
  }

  return { p06Int, p06Frac32, csdTaps, csdMeta };
}

function chunkLines(items, perLine, indent = "    ") {
  const lines = [];
  for (let i = 0; i < items.length; i += perLine) {
    lines.push(indent + items.slice(i, i + perLine).join(", "));
  }
  return lines.join(",\n");
}

function hex32(v) {
  return "0x" + (v >>> 0).toString(16).toUpperCase().padStart(8, "0") + "u";
}

export function renderCHeader(t) {
  const tapLines = [];
  for (let id = 0; id < CSD_SPECS.length; id++) {
    const label = CSD_SPECS[id][1].replace(/_taps$/, "");
    const [off, len] = t.csdMeta[id];
    const pairs = t.csdTaps.slice(off, off + len).map(([sh, sg]) => `{${sh},${sg}}`).join(",");
    const comma = id + 1 < CSD_SPECS.length ? "," : "";
    tapLines.push(`    /* ${id}: ${label} (${len}) */ ${pairs}${comma}`);
  }
  const metaItems = t.csdMeta.map(([off, len]) => `{${off},${len}}`);
  return [
    "/* AUTO-GENERATED by sdk/gen_tables.mjs from engine/P06_ScaleNumerators.v, P07_CsdLadder.v, P08_CsdLadderTable.v. DO NOT EDIT. */",
    "#ifndef SBP_WASM_TABLES_H",
    "#define SBP_WASM_TABLES_H",
    "",
    "#include <stdint.h>",
    "",
    `#define SBP_P06_SCALE_COUNT ${P06_SPECS.length}u`,
    "static const uint32_t P06_INT[SBP_P06_SCALE_COUNT] = {",
    chunkLines(t.p06Int.map((v) => `${v}u`), 8),
    "};",
    "static const uint32_t P06_FRAC32[SBP_P06_SCALE_COUNT] = {",
    chunkLines(t.p06Frac32.map(hex32), 4),
    "};",
    "",
    "typedef struct { int8_t sh; int8_t sg; } csd_tap_t;",
    "typedef struct { uint16_t off; uint16_t len; } csd_meta_t;",
    "",
    `#define SBP_CSD_LADDER_COUNT ${CSD_SPECS.length}u`,
    `static const csd_tap_t CSD_TAPS[${t.csdTaps.length}] = {`,
    tapLines.join("\n"),
    "};",
    "static const csd_meta_t CSD_META[SBP_CSD_LADDER_COUNT] = {",
    chunkLines(metaItems, 8),
    "};",
    "",
    "#endif /* SBP_WASM_TABLES_H */",
    "",
  ].join("\n");
}

export function renderWgslBlock(t) {
  const shLines = [];
  const sgLines = [];
  for (let id = 0; id < CSD_SPECS.length; id++) {
    const [off, len] = t.csdMeta[id];
    const slice = t.csdTaps.slice(off, off + len);
    const comma = id + 1 < CSD_SPECS.length ? "," : "";
    shLines.push("    " + slice.map(([sh]) => String(sh)).join(",") + comma);
    sgLines.push("    " + slice.map(([, sg]) => String(sg)).join(",") + comma);
  }
  return [
    "// BEGIN GENERATED P06/CSD TABLES (sdk/gen_tables.mjs — DO NOT EDIT)",
    `const SBP_P06_SCALE_COUNT: u32 = ${P06_SPECS.length}u;`,
    `const P06_INT = array<u32, ${P06_SPECS.length}>(`,
    chunkLines(t.p06Int.map((v) => `${v}u`), 8),
    ");",
    `const P06_FRAC32 = array<u32, ${P06_SPECS.length}>(`,
    chunkLines(t.p06Frac32.map(hex32), 4),
    ");",
    `const SBP_CSD_LADDER_COUNT: u32 = ${CSD_SPECS.length}u;`,
    `const CSD_SH = array<i32, ${t.csdTaps.length}>(`,
    shLines.join("\n"),
    ");",
    `const CSD_SG = array<i32, ${t.csdTaps.length}>(`,
    sgLines.join("\n"),
    ");",
    `const CSD_OFF = array<u32, ${CSD_SPECS.length}>(`,
    chunkLines(t.csdMeta.map(([off]) => `${off}u`), 8),
    ");",
    `const CSD_LEN = array<u32, ${CSD_SPECS.length}>(`,
    chunkLines(t.csdMeta.map(([, len]) => `${len}u`), 8),
    ");",
    "// END GENERATED P06/CSD TABLES",
  ].join("\n");
}

export function renderJsTables() {
  const formatEnum = (specs) => specs.map(([key], idx) => `  ${key}: ${idx},`).join("\n");
  const formatNames = (specs) => specs.map(([, rocq]) => `  "${rocq}",`).join("\n");
  return [
    "/* AUTO-GENERATED by sdk/gen_tables.mjs. DO NOT EDIT. */",
    "export const P06_SCALES = Object.freeze({",
    formatEnum(P06_SPECS),
    "});",
    "",
    "export const CSD_LADDERS = Object.freeze({",
    formatEnum(CSD_SPECS),
    "});",
    "",
    "export const P06_NAMES = Object.freeze([",
    formatNames(P06_SPECS),
    "]);",
    "",
    "export const CSD_NAMES = Object.freeze([",
    formatNames(CSD_SPECS),
    "]);",
    "",
  ].join("\n");
}

function updateWgslSource(wgslPath, block) {
  const src = fs.readFileSync(wgslPath, "utf8");
  const re = /\/\/ BEGIN GENERATED P06\/CSD TABLES[\s\S]*?\/\/ END GENERATED P06\/CSD TABLES/;
  if (!re.test(src)) throw new Error("Missing BEGIN/END GENERATED P06/CSD TABLES markers in sdk/wgsl/sbp.wgsl");
  return src.replace(re, block);
}

function syncFile(filePath, nextContent, checkOnly) {
  const prev = fs.existsSync(filePath) ? fs.readFileSync(filePath, "utf8") : null;
  if (prev === nextContent) return false;
  if (checkOnly) throw new Error(`Generated artifact out of sync: ${path.relative(root, filePath)}`);
  fs.writeFileSync(filePath, nextContent, "utf8");
  return true;
}

if (import.meta.url === `file://${process.argv[1]}` || process.argv[1]?.endsWith("gen_tables.mjs")) {
  const checkOnly = process.argv.includes("--check");
  const tables = loadCanonicalTables();
  const cHeaderPath = path.join(root, "sdk/wasm/sbp_wasm_tables.h");
  const wgslPath = path.join(root, "sdk/wgsl/sbp.wgsl");
  const jsTablesPath = path.join(root, "sdk/p06_csd_tables.js");

  const wgslBlock = renderWgslBlock(tables);
  const nextWgsl = updateWgslSource(wgslPath, wgslBlock);

  syncFile(cHeaderPath, renderCHeader(tables), checkOnly);
  syncFile(wgslPath, nextWgsl, checkOnly);
  syncFile(jsTablesPath, renderJsTables(), checkOnly);
  console.log(checkOnly
    ? "P06/CSD tables check PASSED (C header, WGSL, JS enum tables in sync with Rocq)"
    : "Generated sdk/wasm/sbp_wasm_tables.h, updated sdk/wgsl/sbp.wgsl, generated sdk/p06_csd_tables.js");
}
