#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render website-theme-matched Complex Ops Triad & Forced Lorenz-96 charts (light/dark SVGs + PDFs)."""
import argparse
import html
import json
import math
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT = REPO_ROOT / "sdk" / "docs" / "plots"
FONT_FAMILY = "system-ui, -apple-system, 'Segoe UI', 'DejaVu Sans', sans-serif"

THEMES = {
    "light": {
        "suffix": "",
        "bg": "#ffffff",
        "panel": "#f7f8fa",
        "grid": "#dfe3e8",
        "axis": "#9aa5b1",
        "text": "#191919",
        "muted": "#5b616a",
        "sbp_16": "#0d9488",
        "sbp_32": "#0f766e",
        "sbp_lc": "#166534",
        "sbp_64": "#0284c7",
        "cordic16": "#d97706",
        "cordic32": "#b45309",
        "half": "#0891b2",
        "bf16": "#64748b",
        "p16": "#dc2626",
        "p32": "#e87e7e",
        "f32": "#7c3aed",
        "f64": "#1d4ed8",
        "ref": "#111827",
    },
    "dark": {
        "suffix": "_dark",
        "bg": "#161920",
        "panel": "#0c0e12",
        "grid": "#2c323c",
        "axis": "#5a6475",
        "text": "#eef1f5",
        "muted": "#9ba3b0",
        "sbp_16": "#2dd4bf",
        "sbp_32": "#14b8a6",
        "sbp_lc": "#34d399",
        "sbp_64": "#38bdf8",
        "cordic16": "#fbbf24",
        "cordic32": "#f59e0b",
        "half": "#22d3ee",
        "bf16": "#94a3b8",
        "p16": "#f87171",
        "p32": "#fca5a5",
        "f32": "#a78bfa",
        "f64": "#60a5fa",
        "ref": "#e5e7eb",
    },
}


def pick_color(name: str, theme: dict) -> str:
    n = name.lower()
    if "polar 64" in n or "sbp64" in n:
        return theme["sbp_64"]
    if "l_c" in n:
        return theme["sbp_lc"]
    if "polar 32" in n or "sbp32" in n:
        return theme["sbp_32"]
    if "polar 16" in n or "sbp16" in n:
        return theme["sbp_16"]
    if "cordic-16" in n:
        return theme["cordic16"]
    if "cordic-32" in n:
        return theme["cordic32"]
    if "half" in n:
        return theme["half"]
    if "bfloat" in n:
        return theme["bf16"]
    if "posit<16" in n:
        return theme["p16"]
    if "posit<32" in n:
        return theme["p32"]
    if "float" in n:
        return theme["f32"]
    return theme["f64"]


def nice_ticks(lo: float, hi: float, max_ticks: int = 6) -> list[float]:
    span = max(hi - lo, 1e-9)
    raw = span / max(max_ticks - 1, 1)
    mag = 10.0 ** math.floor(math.log10(raw))
    for mult in (1.0, 2.0, 2.5, 5.0, 10.0):
        step = mult * mag
        if span / step <= max_ticks:
            break
    start = math.ceil(lo / step - 1e-9) * step
    ticks, v = [], start
    while v <= hi + step * 1e-6:
        ticks.append(0.0 if abs(v) < 1e-9 else v)
        v += step
    return ticks


def fmt_tick(v: float) -> str:
    if abs(v) >= 1000:
        return f"{v:.0f}"
    if abs(v - round(v)) < 1e-6:
        return f"{int(round(v))}"
    return f"{v:.1f}"


def bounds_xy(series, xfn, yfn, pad_y=0.08, clamp_y0=False):
    xs, ys = [], []
    for s in series:
        for x, y in zip(xfn(s), yfn(s)):
            if x is not None and math.isfinite(x):
                xs.append(x)
            if y is not None and math.isfinite(y):
                ys.append(y)
    if not xs or not ys:
        return 0.0, 1.0, 0.0, 1.0
    xlo, xhi = min(xs), max(xs)
    ylo, yhi = min(ys), max(ys)
    if xlo == xhi:
        xlo -= 1.0; xhi += 1.0
    if ylo == yhi:
        ylo -= 0.5; yhi += 0.5
    dy = (yhi - ylo) * pad_y
    ylo = max(0.0, ylo - dy) if clamp_y0 else (ylo - dy)
    return xlo, xhi, ylo, yhi + dy


def draw_frame(parts, px, py, pw, ph, title, xlabel, ylabel, xlo, xhi, ylo, yhi, theme, x_ticks=None):
    panel, grid, axis, text, muted = theme["panel"], theme["grid"], theme["axis"], theme["text"], theme["muted"]
    parts.append(f'<rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}" rx="4" fill="{panel}" stroke="{grid}" stroke-width="1"/>')
    for xt in (x_ticks if x_ticks is not None else nice_ticks(xlo, xhi, 6)):
        xp = px + (xt - xlo) / (xhi - xlo) * pw
        if px - 1 <= xp <= px + pw + 1:
            parts.append(f'<line x1="{xp:.1f}" y1="{py:.1f}" x2="{xp:.1f}" y2="{py + ph:.1f}" stroke="{grid}" stroke-width="0.8"/>')
            parts.append(f'<text x="{xp:.1f}" y="{py + ph + 15:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.2" text-anchor="middle">{fmt_tick(xt)}</text>')
    for yt in nice_ticks(ylo, yhi, 6):
        yp = py + (yhi - yt) / (yhi - ylo) * ph
        if py - 1 <= yp <= py + ph + 1:
            parts.append(f'<line x1="{px:.1f}" y1="{yp:.1f}" x2="{px + pw:.1f}" y2="{yp:.1f}" stroke="{grid}" stroke-width="0.8"/>')
            parts.append(f'<text x="{px - 7:.1f}" y="{yp + 3.5:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.2" text-anchor="end">{fmt_tick(yt)}</text>')
    parts.append(f'<rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}" rx="4" fill="none" stroke="{axis}" stroke-width="1"/>')
    parts.append(f'<text x="{px + pw / 2:.1f}" y="{py - 9:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="13" font-weight="600" text-anchor="middle">{html.escape(title)}</text>')
    parts.append(f'<text x="{px + pw / 2:.1f}" y="{py + ph + 33:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle">{html.escape(xlabel)}</text>')
    parts.append(f'<text x="{px - 40:.1f}" y="{py + ph / 2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle" transform="rotate(-90 {px - 40:.1f} {py + ph / 2:.1f})">{html.escape(ylabel)}</text>')


def draw_lines(parts, clip_id, px, py, pw, ph, series, xfn, yfn, xlo, xhi, ylo, yhi, theme, dots=False):
    parts.append(f'<defs><clipPath id="{clip_id}"><rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}"/></clipPath></defs>')
    parts.append(f'<g clip-path="url(#{clip_id})">')
    for s in sorted(series, key=lambda d: 1 if d["is_sbp"] else 0):
        col = pick_color(s["name"], theme)
        sw = 2.4 if s["is_sbp"] else 1.55
        op = 1.0 if s["is_sbp"] else 0.88
        segs, cur, pts = [], [], []
        for x, y in zip(xfn(s), yfn(s)):
            if x is None or y is None or not (math.isfinite(x) and math.isfinite(y)):
                if len(cur) >= 2:
                    segs.append(cur)
                cur = []
            else:
                sx = px + (x - xlo) / (xhi - xlo) * pw
                sy = py + (yhi - y) / (yhi - ylo) * ph
                cur.append(f"{sx:.2f},{sy:.2f}")
                pts.append((sx, sy))
        if len(cur) >= 2:
            segs.append(cur)
        for seg in segs:
            parts.append(f'<polyline fill="none" stroke="{col}" stroke-width="{sw}" stroke-opacity="{op}" stroke-linejoin="round" stroke-linecap="round" points="{" ".join(seg)}"/>')
        if dots:
            r = 2.0 if s["is_sbp"] else 1.55
            for sx, sy in pts:
                parts.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="{r}" fill="{col}" fill-opacity="{op}"/>')
    parts.append("</g>")


def render_complex(series: list[dict], theme: dict, out_dir: Path, make_pdf: bool) -> None:
    W, H = 1400, 840
    bg, grid, axis, text, muted, panel = theme["bg"], theme["grid"], theme["axis"], theme["text"], theme["muted"], theme["panel"]
    pw, ph = 378.0, 296.0
    xs_col = [74.0, 524.0, 974.0]
    ys_row = [86.0, 466.0]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<text x="{W / 2:.1f}" y="38" fill="{text}" font-family="{FONT_FAMILY}" font-size="20" font-weight="700" text-anchor="middle">'
        f'Complex Ops Triad: SBP Polar / L_C Offset Math vs. Iterative CORDIC &amp; Cartesian Complex</text>',
    ]

    # (0,0) mul
    xlo, xhi, ylo, yhi = bounds_xy(series, lambda s: s["r_x"], lambda s: s["mul_y"], clamp_y0=True)
    draw_frame(parts, xs_col[0], ys_row[0], pw, ph, "complex mul (z1 * z2)", "log10 |z1|", "worst digits of accuracy", xlo, xhi, ylo, yhi, theme)
    draw_lines(parts, "cx_m", xs_col[0], ys_row[0], pw, ph, series, lambda s: s["r_x"], lambda s: s["mul_y"], xlo, xhi, ylo, yhi, theme, dots=True)

    # (0,1) div
    xlo, xhi, ylo, yhi = bounds_xy(series, lambda s: s["r_x"], lambda s: s["div_y"], clamp_y0=True)
    draw_frame(parts, xs_col[1], ys_row[0], pw, ph, "complex div (z1 / z2)", "log10 |z1|", "worst digits of accuracy", xlo, xhi, ylo, yhi, theme)
    draw_lines(parts, "cx_d", xs_col[1], ys_row[0], pw, ph, series, lambda s: s["r_x"], lambda s: s["div_y"], xlo, xhi, ylo, yhi, theme, dots=True)

    # (0,2) rot + recip
    xlo, xhi, ylo, yhi = bounds_xy(series, lambda s: s["r_x"], lambda s: s["rot_y"], clamp_y0=True)
    draw_frame(parts, xs_col[2], ys_row[0], pw, ph, "rotate + recip (1 / (z * e^iθ))", "log10 |z|", "worst digits of accuracy", xlo, xhi, ylo, yhi, theme)
    draw_lines(parts, "cx_r", xs_col[2], ys_row[0], pw, ph, series, lambda s: s["r_x"], lambda s: s["rot_y"], xlo, xhi, ylo, yhi, theme, dots=True)

    # (1,0) 100-step chain + polar offset add/sub drift
    xlo, xhi, ylo, yhi = bounds_xy(series, lambda s: s["chain_x"], lambda s: s["chain_y"], clamp_y0=True)
    off_ys = [y for s in series for y in s.get("offset_chain_y", []) if y is not None and math.isfinite(y)]
    if off_ys:
        yhi = max(yhi, max(off_ys) + 0.8)
    draw_frame(parts, xs_col[0], ys_row[1], pw, ph, "100-step 5-op chain + polar offset add/sub drift", "chain step", "digits of accuracy", xlo, xhi, ylo, yhi, theme)
    draw_lines(parts, "cx_c", xs_col[0], ys_row[1], pw, ph, series, lambda s: s["chain_x"], lambda s: s["chain_y"], xlo, xhi, ylo, yhi, theme, dots=True)
    # Overlay dashed exact 0-ULP polar offset add/sub round-trip drift for SBP Polar / L_C series
    parts.append('<g clip-path="url(#cx_c)">')
    for s in series:
        oy = s.get("offset_chain_y") or []
        if not oy:
            continue
        col = pick_color(s["name"], theme)
        pts_o = []
        for x, y in zip(s["chain_x"], oy):
            if x is not None and y is not None and math.isfinite(x) and math.isfinite(y):
                sx = xs_col[0] + (x - xlo) / (xhi - xlo) * pw
                sy = ys_row[1] + (yhi - y) / (yhi - ylo) * ph
                pts_o.append(f"{sx:.2f},{sy:.2f}")
        if len(pts_o) >= 2:
            parts.append(f'<polyline fill="none" stroke="{col}" stroke-width="1.6" stroke-dasharray="5,4" stroke-opacity="0.85" points="{" ".join(pts_o)}"/>')
    parts.append("</g>")
    parts.append(f'<text x="{xs_col[0] + pw - 8:.1f}" y="{ys_row[1] + 16:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="8.6" text-anchor="end">dashed: polar offset add/sub (0-ULP)</text>')

    # (1,1) accuracy vs cost
    cpx, cpy = xs_col[1], ys_row[1]
    pts_eps, pts_med = [], []
    for s in series:
        c = s["cost"]
        for ok in ("mul", "div", "rot", "add"):
            ev, mv = c.get(f"{ok}_eps"), c.get(f"{ok}_med")
            if ev and mv and ev > 0 and math.isfinite(mv):
                pts_eps.append(math.log10(ev))
                pts_med.append(mv)
    cx_lo = math.floor(min(pts_eps) * 2) / 2 - 0.15 if pts_eps else 5.0
    cx_hi = math.ceil(max(pts_eps) * 2) / 2 + 0.15 if pts_eps else 10.0
    cy_lo = max(0.0, min(pts_med) - 0.8) if pts_med else 0.0
    cy_hi = (max(pts_med) + 0.8) if pts_med else 16.0

    parts.append(f'<rect x="{cpx:.1f}" y="{cpy:.1f}" width="{pw:.1f}" height="{ph:.1f}" rx="4" fill="{panel}" stroke="{grid}" stroke-width="1"/>')
    for ex in range(int(math.floor(cx_lo)), int(math.ceil(cx_hi)) + 1):
        xp = cpx + (ex - cx_lo) / (cx_hi - cx_lo) * pw
        if cpx - 1 <= xp <= cpx + pw + 1:
            parts.append(f'<line x1="{xp:.1f}" y1="{cpy:.1f}" x2="{xp:.1f}" y2="{cpy + ph:.1f}" stroke="{grid}" stroke-width="0.8"/>')
            parts.append(f'<text x="{xp:.1f}" y="{cpy + ph + 15:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.2" text-anchor="middle">10^{ex}</text>')
    for yt in nice_ticks(cy_lo, cy_hi, 6):
        yp = cpy + (cy_hi - yt) / (cy_hi - cy_lo) * ph
        if cpy - 1 <= yp <= cpy + ph + 1:
            parts.append(f'<line x1="{cpx:.1f}" y1="{yp:.1f}" x2="{cpx + pw:.1f}" y2="{yp:.1f}" stroke="{grid}" stroke-width="0.8"/>')
            parts.append(f'<text x="{cpx - 7:.1f}" y="{yp + 3.5:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.2" text-anchor="end">{fmt_tick(yt)}</text>')
    parts.append(f'<rect x="{cpx:.1f}" y="{cpy:.1f}" width="{pw:.1f}" height="{ph:.1f}" rx="4" fill="none" stroke="{axis}" stroke-width="1"/>')
    parts.append(f'<text x="{cpx + pw / 2:.1f}" y="{cpy - 9:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12.1" font-weight="600" text-anchor="middle">accuracy against cost (o mul, s div, ^ rot+recip, + polar add/sub)</text>')
    parts.append(f'<text x="{cpx + pw / 2:.1f}" y="{cpy + ph + 33:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle">evaluations per second (higher is faster)</text>')
    parts.append(f'<text x="{cpx - 40:.1f}" y="{cpy + ph / 2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle" transform="rotate(-90 {cpx - 40:.1f} {cpy + ph / 2:.1f})">median digits of accuracy</text>')

    parts.append(f'<defs><clipPath id="cx_cost"><rect x="{cpx:.1f}" y="{cpy:.1f}" width="{pw:.1f}" height="{ph:.1f}"/></clipPath></defs>')
    parts.append('<g clip-path="url(#cx_cost)">')
    labels = []
    for s in series:
        col = pick_color(s["name"], theme)
        c = s["cost"]
        r = 5.0 if s["is_sbp"] else 4.0
        anchor_pt = None
        for ok in ("mul", "div", "rot", "add"):
            ev, mv = c.get(f"{ok}_eps"), c.get(f"{ok}_med")
            if not (ev and mv and ev > 0 and math.isfinite(mv)):
                continue
            sx = cpx + (math.log10(ev) - cx_lo) / (cx_hi - cx_lo) * pw
            sy = cpy + (cy_hi - mv) / (cy_hi - cy_lo) * ph
            if ok == "mul":
                parts.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="{r:.1f}" fill="{col}" stroke="{panel}" stroke-width="0.7"/>')
            elif ok == "div":
                parts.append(f'<rect x="{sx - r:.1f}" y="{sy - r:.1f}" width="{2 * r:.1f}" height="{2 * r:.1f}" fill="{col}" stroke="{panel}" stroke-width="0.7"/>')
            elif ok == "rot":
                pts_t = f"{sx:.1f},{sy - r * 1.15:.1f} {sx - r * 1.05:.1f},{sy + r * 0.9:.1f} {sx + r * 1.05:.1f},{sy + r * 0.9:.1f}"
                parts.append(f'<polygon points="{pts_t}" fill="{col}" stroke="{panel}" stroke-width="0.7"/>')
            else:
                cr = r * 1.15
                parts.append(f'<line x1="{sx - cr:.1f}" y1="{sy:.1f}" x2="{sx + cr:.1f}" y2="{sy:.1f}" stroke="{col}" stroke-width="2.1" stroke-linecap="round"/>')
                parts.append(f'<line x1="{sx:.1f}" y1="{sy - cr:.1f}" x2="{sx:.1f}" y2="{sy + cr:.1f}" stroke="{col}" stroke-width="2.1" stroke-linecap="round"/>')
            if anchor_pt is None:
                anchor_pt = (sx, sy)
        if anchor_pt:
            labels.append([anchor_pt[0], anchor_pt[1], s["name"], col, s["is_sbp"]])
    labels.sort(key=lambda it: it[1])
    placed = []
    for sx, sy, nm, col, is_sbp in labels:
        lx = sx + 6.0; anc = "start"; est_w = len(nm) * 4.8
        if lx + est_w > cpx + pw - 6.0:
            lx = sx - 6.0; anc = "end"
        ly = sy - 3.0
        for px0, py0, anc0, w0 in placed:
            if abs(ly - py0) < 12.0:
                ax0 = px0 if anc0 == "start" else px0 - w0
                bx0 = px0 + w0 if anc0 == "start" else px0
                ax1 = lx if anc == "start" else lx - est_w
                bx1 = lx + est_w if anc == "start" else lx
                if max(ax0, ax1) < min(bx0, bx1) + 4.0:
                    ly = py0 + 12.2
        ly = max(cpy + 12.0, min(cpy + ph - 6.0, ly))
        placed.append((lx, ly, anc, est_w))
        parts.append(f'<text x="{lx:.1f}" y="{ly:.1f}" fill="{col}" font-family="{FONT_FAMILY}" font-size="8.2" font-weight="{"700" if is_sbp else "500"}" text-anchor="{anc}" stroke="{panel}" stroke-width="2.5" paint-order="stroke">{html.escape(nm)}</text>')
    parts.append("</g>")

    # Legend
    lgx, lgy = xs_col[2] + 32.0, ys_row[1] + 22.0
    row_h = min(23.5, (ph - 40.0) / max(len(series), 1))
    parts.append(f'<text x="{lgx:.1f}" y="{lgy - 6:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12" font-weight="700">Complex Representation</text>')
    for idx, s in enumerate(series):
        col = pick_color(s["name"], theme)
        yy = lgy + 18.0 + idx * row_h
        sw = 2.8 if s["is_sbp"] else 1.8
        fw = "700" if s["is_sbp"] else "400"
        parts.append(f'<line x1="{lgx:.1f}" y1="{yy - 4:.1f}" x2="{lgx + 28:.1f}" y2="{yy - 4:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        parts.append(f'<text x="{lgx + 36:.1f}" y="{yy:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" font-weight="{fw}">{html.escape(s["name"])}</text>')

    parts.append(
        f'<text x="{W / 2:.1f}" y="{H - 12}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.5" text-anchor="middle">'
        f'SBP Polar (P00G) &amp; L_C (N07/P00J) run pure SDK offset math (zero precomputed tables, zero floats, zero iterations) vs. live iterative CORDIC &amp; Cartesian complex (113-bit __float128 truth).</text>'
    )
    parts.append("</svg>")
    out_svg = out_dir / f"triad_complex_ops{theme['suffix']}.svg"
    out_svg.write_text("\n".join(parts), encoding="utf-8")
    if make_pdf:
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(out_svg.with_suffix(".pdf")), str(out_svg)], check=True)


def render_l96(l96: dict, theme: dict, out_dir: Path, make_pdf: bool) -> None:
    series = l96["series"]
    Fs = l96["Fs"]
    f9_t = l96["f9_t"]
    f16_t = l96["f16_t"]
    f16_en_ref = l96["f16_energy_ref"]
    nf2 = l96["f16_ball_NF2"]

    W, H = 1400, 840
    bg, grid, axis, text, muted, panel = theme["bg"], theme["grid"], theme["axis"], theme["text"], theme["muted"], theme["panel"]
    pw, ph = 378.0, 296.0
    xs_col = [74.0, 524.0, 974.0]
    ys_row = [86.0, 466.0]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<text x="{W / 2:.1f}" y="38" fill="{text}" font-family="{FONT_FAMILY}" font-size="19.5" font-weight="700" text-anchor="middle">'
        f'Forced Chaotic Lorenz-96 (N = {l96["N"]} Chebyshev-Mertens, F = 9..32, NO Relaxers) — SBP (rho, theta)</text>',
    ]

    # (0,0) F=9 divergence
    xlo, xhi, ylo, yhi = 0.0, 8.0, -18.0, 2.0
    draw_frame(parts, xs_col[0], ys_row[0], pw, ph, "F = 9 trajectory error vs q128", "time t (dt = 0.01)", "log10 rel L2 error", xlo, xhi, ylo, yhi, theme, x_ticks=[0, 2, 4, 6, 8])
    draw_lines(parts, "l9_e", xs_col[0], ys_row[0], pw, ph, series, lambda _: f9_t, lambda s: s["f9_err"], xlo, xhi, ylo, yhi, theme)

    # (0,1) F=16 divergence
    xlo, xhi, ylo, yhi = 0.0, 5.0, -18.0, 2.0
    draw_frame(parts, xs_col[1], ys_row[0], pw, ph, "F = 16 trajectory error vs q128", "time t (dt = 0.01)", "log10 rel L2 error", xlo, xhi, ylo, yhi, theme, x_ticks=[0, 1, 2, 3, 4, 5])
    draw_lines(parts, "l16_e", xs_col[1], ys_row[0], pw, ph, series, lambda _: f16_t, lambda s: s["f16_err"], xlo, xhi, ylo, yhi, theme)

    # (0,2) F=16 energy vs absorbing ball NF^2
    vals_en = [v for s in series for v in s["f16_energy"] if v is not None and math.isfinite(v)] + f16_en_ref + [nf2]
    en_hi = min(max(vals_en) * 1.1, nf2 * 1.35)
    draw_frame(parts, xs_col[2], ys_row[0], pw, ph, "F = 16 energy ||x||² vs ball NF²", "time t (dt = 0.01)", "energy ||x||_2^2", 0.0, 5.0, 0.0, en_hi, theme, x_ticks=[0, 1, 2, 3, 4, 5])
    # Dashed NF^2 line
    ynf = ys_row[0] + (en_hi - nf2) / en_hi * ph
    parts.append(f'<line x1="{xs_col[2]:.1f}" y1="{ynf:.1f}" x2="{xs_col[2] + pw:.1f}" y2="{ynf:.1f}" stroke="{theme["ref"]}" stroke-width="1.3" stroke-dasharray="6,4"/>')
    parts.append(f'<text x="{xs_col[2] + pw - 6:.1f}" y="{ynf - 5:.1f}" fill="{theme["ref"]}" font-family="{FONT_FAMILY}" font-size="9.5" text-anchor="end">NF² = {int(nf2):,}</text>')
    draw_lines(parts, "l16_en", xs_col[2], ys_row[0], pw, ph, series, lambda _: f16_t, lambda s: s["f16_energy"], 0.0, 5.0, 0.0, en_hi, theme)

    # (1,0) advection invariant sweep
    xlo, xhi, ylo, yhi = min(Fs) - 1.0, max(Fs) + 1.0, -18.5, 0.5
    draw_frame(parts, xs_col[0], ys_row[1], pw, ph, "advection invariant <x, A(x)> / ||x||³", "forcing F", "mean log10 |<x,A>|/||x||³", xlo, xhi, ylo, yhi, theme, x_ticks=Fs)
    draw_lines(parts, "l_adv", xs_col[0], ys_row[1], pw, ph, series, lambda _: Fs, lambda s: s["sweep_adv"], xlo, xhi, ylo, yhi, theme, dots=True)
    parts.append(f'<text x="{xs_col[0] + pw / 2:.1f}" y="{ys_row[1] + ph * 0.48:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10" text-anchor="middle">exact skew-symmetry: ⟨x, A(x)⟩ = 0 (all finite at −18 floor)</text>')

    # (1,1) predictability horizon vs F
    draw_frame(parts, xs_col[1], ys_row[1], pw, ph, "predictability horizon (rel err ≤ 0.1)", "forcing F", "time t_valid (s, max 5.0)", xlo, xhi, 0.0, 5.3, theme, x_ticks=Fs)
    draw_lines(parts, "l_tv", xs_col[1], ys_row[1], pw, ph, series, lambda _: Fs, lambda s: s["sweep_tvalid"], xlo, xhi, 0.0, 5.3, theme, dots=True)

    # Legend
    lgx, lgy = xs_col[2] + 32.0, ys_row[1] + 22.0
    row_h = min(25.0, (ph - 44.0) / max(len(series), 1))
    parts.append(f'<text x="{lgx:.1f}" y="{lgy - 6:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12" font-weight="700">Arithmetic (No Relaxers)</text>')
    for idx, s in enumerate(series):
        col = pick_color(s["name"], theme)
        yy = lgy + 18.0 + idx * row_h
        sw = 2.8 if s["is_sbp"] else 1.8
        fw = "700" if s["is_sbp"] else "400"
        ok_n = sum(1 for v in s["sweep_ok"] if v)
        parts.append(f'<line x1="{lgx:.1f}" y1="{yy - 4:.1f}" x2="{lgx + 28:.1f}" y2="{yy - 4:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        parts.append(f'<text x="{lgx + 36:.1f}" y="{yy:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="10.8" font-weight="{fw}">{html.escape(s["name"])} ({ok_n}/{len(Fs)} finite)</text>')

    parts.append(
        f'<text x="{W / 2:.1f}" y="{H - 12}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.5" text-anchor="middle">'
        f'Unrelaxed cyclic Lorenz-96 (P87al_Lorenz96PolyhedronPerturbationCore.v): dx_i/dt = (x_(i+1)-x_(i-2))x_(i-1) - x_i + F. SBP (rho, theta) uses pure SDK offset math with zero float conversions in RK4.</text>'
    )
    parts.append("</svg>")
    out_svg = out_dir / f"l96_forced_no_relaxers{theme['suffix']}.svg"
    out_svg.write_text("\n".join(parts), encoding="utf-8")
    if make_pdf:
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(out_svg.with_suffix(".pdf")), str(out_svg)], check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True, help="Path to complex_l96_data.json")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--no-pdf", action="store_true")
    args = parser.parse_args()

    data = json.loads(args.data.read_text(encoding="utf-8"))
    args.out.mkdir(parents=True, exist_ok=True)
    for tname, theme in THEMES.items():
        render_complex(data["complex_ops"], theme, args.out, make_pdf=(tname == "light" and not args.no_pdf))
        render_l96(data["l96_forced"], theme, args.out, make_pdf=(tname == "light" and not args.no_pdf))
    print(f"Rendered 4 SVGs + {0 if args.no_pdf else 2} vector PDFs -> {args.out}")


if __name__ == "__main__":
    main()
