#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render website-theme-matched (light + dark) Stillwater Universal benchmark SVGs (+ vector PDFs for LaTeX)."""
import argparse
import base64
import html
import io
import json
import math
import subprocess
from pathlib import Path
import numpy as np
from PIL import Image

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_DATA = Path(
    "/home/evd/.gemini/antigravity-cli/brain/f34180fb-d30c-4a15-9380-dfaf77ca32c3/scratch/plot_data.json"
)
DEFAULT_OUT = REPO_ROOT / "sdk" / "docs" / "plots"
SVG_TMP = Path("/tmp/sbp_plot_svgs")
MONOGRAPH_LIGHT_PDFS = (
    "precision_profile_16bit",
    "precision_profile_32bit",
    "precision_profile_64bit",
    "closure_maps_8bit",
    "throughput_32bit",
)
FONT_FAMILY = "system-ui, -apple-system, 'Segoe UI', 'DejaVu Sans', sans-serif"

# Exact CSS design tokens matching papers/cards/assets/card.css.
THEMES = {
    "light": {
        "suffix": "",
        "bg": "#ffffff",       # --page
        "panel": "#f7f8fa",    # --bg
        "grid": "#dfe3e8",     # --line
        "axis": "#cbd2db",     # --dim-bd
        "text": "#191919",     # --ink
        "muted": "#5b616a",    # --ink2
        "sbp_primary": "#0f766e",   # --accent
        "sbp_secondary": "#0d9488", # teal-600
        "sbp_tertiary": "#166534",  # --ok-ink
        "sbp_plastic": "#0284c7",   # sky-600
        "f128": "#1e293b",          # slate-800
        "posit": "#dc2626",         # red-600
        "lns": "#3730a3",           # --cond-ink
        "takum": "#c2410c",         # orange-700
        "fp": "#b45309",            # --warn-ink
        "ieee": "#64748b",          # slate-500
        "closure_rgb": [
            [21, 128, 61],   # 0 Exact (emerald-700)
            [217, 119, 6],   # 1 Rounded (amber-600)
            [8, 145, 178],   # 2 Auto-Rebased (cyan-600)
            [220, 38, 38],   # 3 Overflow / Sat (red-600)
            [124, 58, 237],  # 4 Underflow to 0 (violet-600)
            [148, 163, 184], # 5 NaN / NaR (slate-400)
        ],
        "closure_hex": ["#15803d", "#0891b2", "#d97706", "#dc2626", "#7c3aed", "#94a3b8"],
    },
    "dark": {
        "suffix": "_dark",
        "bg": "#161920",       # --page
        "panel": "#0c0e12",    # --bg
        "grid": "#2c323c",     # --line
        "axis": "#4b5362",     # --dim-bd
        "text": "#eef1f5",     # --ink
        "muted": "#9ba3b0",    # --ink2
        "sbp_primary": "#2dd4bf",   # --accent
        "sbp_secondary": "#14b8a6", # teal-500
        "sbp_tertiary": "#34d399",  # emerald-400
        "sbp_plastic": "#38bdf8",   # sky-400
        "f128": "#e2e8f0",          # slate-200
        "posit": "#f87171",         # red-400
        "lns": "#a5b4fc",           # indigo-300
        "takum": "#fb923c",         # orange-400
        "fp": "#fbbf24",            # --warn-ink
        "ieee": "#94a3b8",          # slate-400
        "closure_rgb": [
            [16, 185, 129],  # 0 Exact (emerald-500)
            [245, 158, 11],  # 1 Rounded (amber-500)
            [45, 212, 191],  # 2 Auto-Rebased (teal-400)
            [239, 68, 68],   # 3 Overflow / Sat (red-500)
            [167, 139, 250], # 4 Underflow to 0 (violet-400)
            [71, 85, 105],   # 5 NaN / NaR (slate-600)
        ],
        "closure_hex": ["#10b981", "#2dd4bf", "#f59e0b", "#ef4444", "#a78bfa", "#475569"],
    },
}


def write_svg(svg_text: str, out_svg: Path) -> None:
    out_svg.write_text(svg_text, encoding="utf-8")


def export_vector_pdf(svg_path: Path) -> None:
    pdf_path = svg_path.with_suffix(".pdf")
    subprocess.run(
        ["rsvg-convert", "-f", "pdf", "-o", str(pdf_path), str(svg_path)],
        check=True,
    )


def render_profile(
    data: dict,
    theme: dict,
    out_dir: Path,
    section_key: str,
    title: str,
    subtitle: str,
    stem: str,
    series_styles: list,
    y_min: float,
    y_max: float,
    x_ticks: list,
    y_ticks: list,
    annotate_note: str,
    callouts: list | None = None,
) -> None:
    sec = data[section_key]
    xs = sec["x"]
    x_lo, x_hi = xs[0], xs[-1]
    W, H = 1400, 740
    pl, pr, pt, pb = 92, 292, 96, 86
    pw, ph = W - pl - pr, H - pt - pb

    def sx(x: float) -> float:
        return pl + (x - x_lo) / (x_hi - x_lo) * pw

    def sy(y: float) -> float:
        return pt + (y_max - y) / (y_max - y_min) * ph

    bg, panel, grid, axis = theme["bg"], theme["panel"], theme["grid"], theme["axis"]
    text, muted = theme["text"], theme["muted"]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" rx="6" fill="{panel}" stroke="{grid}" stroke-width="1.2"/>',
        f'<text x="{pl}" y="42" fill="{text}" font-family="{FONT_FAMILY}" font-size="25" font-weight="700">{html.escape(title)}</text>',
        f'<text x="{pl}" y="69" fill="{muted}" font-family="{FONT_FAMILY}" font-size="14">{html.escape(subtitle)}</text>',
    ]

    for xt in x_ticks:
        xp = sx(xt)
        parts.append(f'<line x1="{xp:.1f}" y1="{pt}" x2="{xp:.1f}" y2="{pt+ph}" stroke="{grid}" stroke-width="1" stroke-dasharray="3,4"/>')
        parts.append(f'<text x="{xp:.1f}" y="{pt+ph+24}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="12" text-anchor="middle">10^{xt}</text>')
    for yt in y_ticks:
        yp = sy(yt)
        parts.append(f'<line x1="{pl}" y1="{yp:.1f}" x2="{pl+pw}" y2="{yp:.1f}" stroke="{grid}" stroke-width="1"/>')
        parts.append(f'<text x="{pl-12}" y="{yp+4:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="12" text-anchor="end">{yt}</text>')

    parts.append(f'<rect x="{pl}" y="{pt}" width="{pw}" height="{ph}" rx="6" fill="none" stroke="{axis}" stroke-width="1"/>')
    parts.append(f'<text x="{pl + pw/2:.1f}" y="{H-26}" fill="{text}" font-family="{FONT_FAMILY}" font-size="14" text-anchor="middle">Magnitude |x| (log10 scale)</text>')
    parts.append(f'<text x="28" y="{pt + ph/2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="14" text-anchor="middle" transform="rotate(-90 28 {pt + ph/2:.1f})">Effective Precision (bits = -log2(max rel err))</text>')

    parts.append(f'<defs><clipPath id="cp"><rect x="{pl}" y="{pt}" width="{pw}" height="{ph}"/></clipPath></defs>')
    parts.append('<g clip-path="url(#cp)">')

    for name, color_key, sw, dash in series_styles:
        color = theme[color_key]
        ys = sec[name]
        segs, cur = [], []
        for x, y in zip(xs, ys):
            if y is None or not math.isfinite(y):
                if len(cur) >= 2:
                    segs.append(cur)
                cur = []
            else:
                yy = max(y_min - 2.0, min(y_max + 2.0, y))
                cur.append(f"{sx(x):.2f},{sy(yy):.2f}")
        if len(cur) >= 2:
            segs.append(cur)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        for seg in segs:
            parts.append(
                f'<polyline fill="none" stroke="{color}" stroke-width="{sw}" '
                f'stroke-linejoin="round" stroke-linecap="round"{da} points="{" ".join(seg)}"/>'
            )
    parts.append("</g>")

    if callouts:
        for cx, cy, label, color_key, anchor in callouts:
            color = theme[color_key]
            parts.append(
                f'<text x="{sx(cx):.1f}" y="{sy(cy):.1f}" fill="{color}" '
                f'font-family="{FONT_FAMILY}" font-size="11" font-weight="700" '
                f'text-anchor="{anchor}" stroke="{panel}" stroke-width="3.5" '
                f'paint-order="stroke">{html.escape(label)}</text>'
            )

    lx, ly = pl + pw + 24, pt + 20
    parts.append(f'<rect x="{lx-10}" y="{ly-18}" width="258" height="{len(series_styles)*32 + 40}" rx="8" fill="{panel}" stroke="{grid}" stroke-width="1.2"/>')
    parts.append(f'<text x="{lx+4}" y="{ly+4}" fill="{text}" font-family="{FONT_FAMILY}" font-size="13" font-weight="700">Number Format</text>')
    for idx, (name, color_key, sw, dash) in enumerate(series_styles):
        color = theme[color_key]
        yy = ly + 32 + idx * 32
        da = f' stroke-dasharray="{dash}"' if dash else ""
        parts.append(f'<line x1="{lx+4}" y1="{yy-4}" x2="{lx+34}" y2="{yy-4}" stroke="{color}" stroke-width="{sw}"{da}/>')
        parts.append(f'<text x="{lx+42}" y="{yy}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12.5">{html.escape(name)}</text>')

    parts.append(f'<text x="{pl}" y="{H-6}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="11.5">{html.escape(annotate_note)}</text>')
    parts.append("</svg>")
    out_svg = out_dir / f"{stem}{theme['suffix']}.svg"
    write_svg("\n".join(parts), out_svg)


def render_closure_maps(data: dict, theme: dict, out_dir: Path) -> None:
    palette = np.array(theme["closure_rgb"], dtype=np.uint8)
    hex_c = theme["closure_hex"]
    legend_items = [
        ("Exact (0 ULP)", hex_c[0]),
        ("Auto-Rebased (SBP B→Bᵏ)", hex_c[1]),
        ("Rounded (inexact)", hex_c[2]),
        ("Overflow / Sat / ±∞", hex_c[3]),
        ("Underflow → 0", hex_c[4]),
        ("NaN / NaR", hex_c[5]),
    ]
    panels = [
        ("SBP8_mul", "SBP8 (unit_mul)"),
        ("posit8_2_mul", "posit<8,2> (mul)"),
        ("lns8_4_mul", "lns<8,4> (mul)"),
        ("fp8e4m3_mul", "cfloat<8,4> FP8 (mul)"),
        ("SBP8_add", "SBP8 (P00F.vadd)"),
        ("posit8_2_add", "posit<8,2> (add)"),
        ("lns8_4_add", "lns<8,4> (add)"),
        ("fp8e4m3_add", "cfloat<8,4> FP8 (add)"),
    ]

    W, H = 1600, 960
    cell, gap_x, gap_y, ox, oy = 292, 68, 92, 96, 148
    bg, axis, text, muted = theme["bg"], theme["axis"], theme["text"], theme["muted"]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<text x="52" y="46" fill="{text}" font-family="{FONT_FAMILY}" font-size="25" font-weight="700">8-bit Exhaustive Arithmetic Closure Maps (256 × 256 = 65,536 pairs)</text>',
        f'<text x="52" y="72" fill="{muted}" font-family="{FONT_FAMILY}" font-size="14">Value-ordered axes (−max → 0 → +max, NaN/NaR at outer edge) · Generated inside stillwater/universal:latest</text>',
    ]

    lx = 52.0
    for label, color in legend_items:
        parts.append(f'<rect x="{lx:.1f}" y="92" width="16" height="16" rx="3" fill="{color}"/>')
        parts.append(f'<text x="{lx+22:.1f}" y="105" fill="{text}" font-family="{FONT_FAMILY}" font-size="13">{html.escape(label)}</text>')
        lx += 24 + len(label) * 7.8 + 26

    parts.append(f'<text x="34" y="{oy + cell/2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="16" font-weight="700" text-anchor="middle" transform="rotate(-90 34 {oy + cell/2:.1f})">MULTIPLY</text>')
    parts.append(f'<text x="34" y="{oy + cell + gap_y + cell/2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="16" font-weight="700" text-anchor="middle" transform="rotate(-90 34 {oy + cell + gap_y + cell/2:.1f})">ADD / vadd</text>')

    closure = data["closure8"]
    for idx, (key, title) in enumerate(panels):
        row, col = idx // 4, idx % 4
        x, y = ox + col * (cell + gap_x), oy + row * (cell + gap_y)
        entry = closure[key]
        arr = (np.frombuffer(entry["grid"].encode("ascii"), dtype=np.uint8) - ord("0")).reshape((256, 256))
        rgb = palette[arr[::-1, :]]
        buf = io.BytesIO()
        Image.fromarray(rgb, mode="RGB").save(buf, format="PNG")
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")

        c = entry["counts"]
        pct = [100.0 * v / 65536.0 for v in c]
        cap1 = f"Exact {pct[0]:.1f}% · Rebase {pct[2]:.1f}% · Round {pct[1]:.1f}%"
        cap2 = f"Ovf/Sat {pct[3]:.1f}% · Udf {pct[4]:.1f}% · NaN {pct[5]:.1f}%"

        parts.append(f'<text x="{x + cell/2:.1f}" y="{y - 10}" fill="{text}" font-family="{FONT_FAMILY}" font-size="14.5" font-weight="700" text-anchor="middle">{html.escape(title)}</text>')
        parts.append(f'<image x="{x}" y="{y}" width="{cell}" height="{cell}" href="data:image/png;base64,{b64}" xlink:href="data:image/png;base64,{b64}" style="image-rendering:pixelated"/>')
        parts.append(f'<rect x="{x}" y="{y}" width="{cell}" height="{cell}" fill="none" stroke="{axis}" stroke-width="1.2"/>')
        parts.append(f'<text x="{x + cell/2:.1f}" y="{y + cell + 18}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11.2" text-anchor="middle">{html.escape(cap1)}</text>')
        parts.append(f'<text x="{x + cell/2:.1f}" y="{y + cell + 34}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle">{html.escape(cap2)}</text>')

    parts.append(f'<text x="52" y="{H - 18}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="11.5">Note: SBP8 unit_mul &amp; P00F.vadd operate purely by exact integer displacement (0% rounding error); out-of-range finite results auto-rebase instead of saturating/overflowing.</text>')
    parts.append("</svg>")
    out_svg = out_dir / f"closure_maps_8bit{theme['suffix']}.svg"
    write_svg("\n".join(parts), out_svg)


def render_throughput_32bit(theme: dict, out_dir: Path) -> None:
    # Exact measurements from universal_benchmark_results_v2.txt (GCC 13.3.0, -O3 -march=native).
    groups = [
        ("32-bit Multiply (Mops/s)", [
            ("IEEE float (HW)",    1356.27, "ieee"),
            ("lns<32,23>",          590.61, "lns"),
            ("SBP32 unit_mul_sat",  459.44, "sbp_primary"),
            ("SBP32 unit_mul",      400.23, "sbp_secondary"),
            ("takum_log<32,3>",     180.40, "takum"),
            ("cfloat<32,8>",        110.71, "fp"),
            ("posit<32,2>",          22.77, "posit"),
        ]),
        ("32-bit Divide (Mops/s)", [
            ("lns<32,23>",          633.61, "lns"),
            ("SBP32 unit_div",      448.89, "sbp_secondary"),
            ("IEEE float (HW)",     387.44, "ieee"),
            ("takum_log<32,3>",     180.21, "takum"),
            ("posit<32,2>",           9.61, "posit"),
            ("cfloat<32,8>",          7.39, "fp"),
        ]),
        ("32-bit Add / Offset vadd (Mops/s)", [
            ("SBP32 wline_add",    2022.83, "sbp_tertiary"),
            ("IEEE float (HW)",    1335.23, "ieee"),
            ("SBP32 vadd_sat",      404.70, "sbp_primary"),
            ("SBP32 vadd",          351.25, "sbp_secondary"),
            ("cfloat<32,8>",        115.67, "fp"),
            ("posit<32,2>",          17.31, "posit"),
            ("lns<32,23>",            9.52, "lns"),
        ]),
        ("32-bit Complex / Polar Divide (Mops/s)", [
            ("SBP Polar32 div",     376.40, "sbp_primary"),
            ("std::complex<float>",  76.80, "ieee"),
            ("complex<posit<32,2>>",  1.38, "posit"),
        ]),
    ]

    W, H = 1400, 820
    bg, panel, grid = theme["bg"], theme["panel"], theme["grid"]
    text, muted = theme["text"], theme["muted"]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<text x="48" y="44" fill="{text}" font-family="{FONT_FAMILY}" font-size="25" font-weight="700">32-bit Scalar &amp; Polar Throughput Comparison (log scale, Mops/s)</text>',
        f'<text x="48" y="70" fill="{muted}" font-family="{FONT_FAMILY}" font-size="14">Measured inside stillwater/universal:latest · GCC 13.3.0 · C++20 · -O3 -march=native · Post-P00F.vadd &amp; inline C11 fast paths</text>',
    ]

    log_lo, log_hi = 0.0, 3.6
    ticks = [1, 10, 100, 1000]
    positions = [
        (48, 106, 636, 318),
        (716, 106, 636, 318),
        (48, 456, 636, 318),
        (716, 456, 636, 318),
    ]

    for (gtitle, rows), (gx, gy, gw, gh) in zip(groups, positions):
        parts.append(f'<rect x="{gx}" y="{gy}" width="{gw}" height="{gh}" rx="8" fill="{panel}" stroke="{grid}" stroke-width="1.2"/>')
        parts.append(f'<text x="{gx+18}" y="{gy+30}" fill="{text}" font-family="{FONT_FAMILY}" font-size="15.5" font-weight="700">{html.escape(gtitle)}</text>')
        bl, br = gx + 195, gx + gw - 74
        bw = br - bl
        top, bot = gy + 50, gy + gh - 34

        for t in ticks:
            tx = bl + (math.log10(t) - log_lo) / (log_hi - log_lo) * bw
            parts.append(f'<line x1="{tx:.1f}" y1="{top}" x2="{tx:.1f}" y2="{bot}" stroke="{grid}" stroke-width="1" stroke-dasharray="3,4"/>')
            parts.append(f'<text x="{tx:.1f}" y="{bot+18}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle">{t}</text>')

        slot = (bot - top) / max(len(rows), 1)
        bh = min(26, slot * 0.66)
        for i, (label, val, color_key) in enumerate(rows):
            cy = top + i * slot + slot / 2
            y0 = cy - bh / 2
            frac = (math.log10(max(val, 1.0)) - log_lo) / (log_hi - log_lo)
            w = max(4.0, frac * bw)
            parts.append(f'<text x="{bl-10}" y="{cy+4:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12" text-anchor="end">{html.escape(label)}</text>')
            parts.append(f'<rect x="{bl}" y="{y0:.1f}" width="{w:.1f}" height="{bh:.1f}" rx="4" fill="{theme[color_key]}"/>')
            parts.append(f'<text x="{bl + w + 8:.1f}" y="{cy+4:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11.5" font-weight="600">{val:.1f}</text>')

    parts.append(f'<text x="48" y="{H - 16}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="11.5">Higher is faster. SBP32 vadd/vadd_sat operate in the P00F sign-mirror offset domain; wline_add is the modular 32-bit ring kernel; IEEE float/posit/lns add are linear real-space.</text>')
    parts.append("</svg>")
    out_svg = out_dir / f"throughput_32bit{theme['suffix']}.svg"
    write_svg("\n".join(parts), out_svg)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DEFAULT_DATA, help="Path to plot_data.json")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output directory for SVG plots")
    parser.add_argument("--no-pdf", action="store_true", help="Skip vector PDF export for monograph figures")
    args = parser.parse_args()

    if not args.data.exists():
        raise SystemExit(f"plot_data.json not found: {args.data}")

    args.out.mkdir(parents=True, exist_ok=True)
    data = json.loads(args.data.read_text(encoding="utf-8"))

    for tname, theme in THEMES.items():
        render_profile(
            data, theme, args.out,
            "profile16",
            "16-bit Precision & Rebase Dynamic Range Profile",
            "Worst-case precision −log₂(max rel err) across |x| ∈ [10⁻¹⁶, 10¹⁶] (32 decades) · 128 samples/bin · SBP auto-rebase B → Bᵏ",
            "precision_profile_16bit",
            [
                ("SBP16 (base plastic, rebase)", "sbp_plastic", 2.8, ""),
                ("SBP16 (base 2, rebase)", "sbp_primary", 3.0, ""),
                ("SBP16 (base e, rebase)", "sbp_tertiary", 2.6, ""),
                ("SBP16 (base 2, k=1)", "sbp_secondary", 1.8, "5,4"),
                ("Polar16 rho (8-bit, rebase)", "sbp_secondary", 2.0, "2,2"),
                ("posit<16,2>", "posit", 2.2, ""),
                ("lns<16,8>", "lns", 2.0, ""),
                ("takum_log<16,3>", "takum", 2.0, ""),
                ("half (FP16)", "fp", 2.0, "6,3"),
                ("bfloat16", "ieee", 1.8, "4,4"),
            ],
            y_min=0, y_max=15.5,
            x_ticks=[-16, -12, -8, -4, 0, 4, 8, 12, 16],
            y_ticks=[0, 2, 4, 6, 8, 10, 12, 14],
            annotate_note="With auto-rebase (B → Bᵏ), SBP16 base plastic holds 13.8 bits at k=1 (+1.8b over base e) and >9.7 bits past 10±16 with zero subnormal cliff.",
            callouts=[
                (-15.6, 14.6, "← B→Bᵏ unbounded", "sbp_plastic", "start"),
                (15.6, 14.6, "B→Bᵏ unbounded →", "sbp_plastic", "end"),
                (0.0, 14.25, "plastic k=1 (13.8b)", "sbp_plastic", "middle"),
                (-6.8, 13.15, "base 2 k=1 (12.5b)", "sbp_primary", "middle"),
                (3.6, 12.15, "k=2", "sbp_primary", "middle"),
                (6.0, 11.55, "k=3", "sbp_primary", "middle"),
                (8.4, 11.15, "k=4", "sbp_primary", "middle"),
                (10.8, 10.82, "k=5", "sbp_primary", "middle"),
                (13.2, 10.55, "k=6", "sbp_primary", "middle"),
                (15.1, 10.32, "k=7", "sbp_primary", "middle"),
            ],
        )
        render_profile(
            data, theme, args.out,
            "profile32",
            "32-bit Precision & Rebase Dynamic Range Profile",
            "Worst-case precision −log₂(max rel err) across |x| ∈ [10⁻¹²⁰, 10¹²⁰] (240 decades) · 128 samples/bin · SBP auto-rebase B → Bᵏ",
            "precision_profile_32bit",
            [
                ("SBP32 (base plastic, rebase)", "sbp_plastic", 2.8, ""),
                ("SBP32 (base 2, rebase)", "sbp_primary", 3.0, ""),
                ("SBP32 (base e, rebase)", "sbp_tertiary", 2.6, ""),
                ("SBP32 (base e, k=1)", "sbp_secondary", 1.8, "5,4"),
                ("Polar32 rho (16-bit, rebase)", "sbp_secondary", 2.0, "2,2"),
                ("posit<32,2>", "posit", 2.2, ""),
                ("lns<32,23>", "lns", 2.0, "6,4"),
                ("takum_log<32,3>", "takum", 2.0, ""),
                ("IEEE float", "ieee", 2.0, "4,3"),
            ],
            y_min=0, y_max=30,
            x_ticks=[-120, -96, -72, -48, -24, 0, 24, 48, 72, 96, 120],
            y_ticks=[0, 5, 10, 15, 20, 25, 30],
            annotate_note="With auto-rebase (B → Bᵏ), SBP32 base plastic holds 25.8 bits at k=1 and >22.8 bits past 10±120 (base e: >22.4b past 10±120, >21.4b past IEEE double's 10±308 at k=6).",
            callouts=[
                (-117.0, 27.6, "← B→Bᵏ unbounded", "sbp_plastic", "start"),
                (117.0, 27.6, "B→Bᵏ unbounded →", "sbp_plastic", "end"),
                (-38.0, 26.85, "plastic k=1 (25.8b)", "sbp_plastic", "middle"),
                (-38.0, 22.75, "base e k=1 (24.0b)", "sbp_tertiary", "middle"),
                (83.0, 24.75, "k=2 (base e: 23.0b)", "sbp_tertiary", "middle"),
                (-83.0, 24.75, "k=2 (base e: 23.0b)", "sbp_tertiary", "middle"),
                (114.5, 21.15, "k=3", "sbp_tertiary", "middle"),
                (-114.5, 21.15, "k=3", "sbp_tertiary", "middle"),
            ],
        )
        render_profile(
            data, theme, args.out,
            "profile64",
            "64-bit Precision & Rebase Dynamic Range Profile (vs. IEEE f128)",
            "Worst-case precision −log₂(max rel err) across |x| ∈ [10⁻⁸⁰⁰⁰, 10⁸⁰⁰⁰] (16,000 decades) · 128 samples/bin · SBP auto-rebase B → Bᵏ",
            "precision_profile_64bit",
            [
                ("SBP64 (base plastic, rebase)", "sbp_plastic", 2.8, ""),
                ("SBP64 (base 2, rebase)", "sbp_primary", 3.0, ""),
                ("SBP64 (base e, rebase)", "sbp_tertiary", 2.6, ""),
                ("SBP64 (base e, k=1)", "sbp_secondary", 1.8, "5,4"),
                ("Polar64 rho (32-bit, rebase)", "sbp_secondary", 2.0, "2,2"),
                ("IEEE f128 (binary128)", "f128", 2.4, "7,3"),
                ("IEEE double", "ieee", 2.0, "4,3"),
                ("posit<64,2>", "posit", 2.2, ""),
                ("lns<64,52>", "lns", 2.0, "6,4"),
                ("takum_log<64,3>", "takum", 2.0, ""),
            ],
            y_min=0, y_max=125,
            x_ticks=[-8000, -6000, -4000, -2000, 0, 2000, 4000, 6000, 8000],
            y_ticks=[0, 20, 40, 60, 80, 100, 120],
            annotate_note="IEEE f128 holds 113 bits across 10±4932 before its subnormal cliff/overflow wall. SBP64 (half the width) reaches 50.8b at k=1 (plastic), covers f128's range with base 2, and hits 10±7115 at k=1 (base e).",
            callouts=[
                (-7800.0, 56.5, "← B→Bᵏ unbounded", "sbp_plastic", "start"),
                (7800.0, 56.5, "B→Bᵏ unbounded →", "sbp_plastic", "end"),
                (0.0, 117.5, "IEEE f128 (113b, ±4932 cliff)", "f128", "middle"),
                (-2800.0, 57.0, "plastic k=1 (50.8b)", "sbp_plastic", "middle"),
                (3100.0, 41.5, "base 2 k=1 (±4932, 49.5b)", "sbp_primary", "middle"),
                (-5180.0, 41.5, "base e k=1 (±7115, 49.0b)", "sbp_tertiary", "end"),
                (-4950.0, 12.0, "f128 cliff", "f128", "end"),
                (4940.0, 12.0, "f128 wall", "f128", "start"),
            ],
        )
        render_closure_maps(data, theme, args.out)
        render_throughput_32bit(theme, args.out)
        print(f"Rendered 4 {tname} SVGs -> {args.out}")

    if not args.no_pdf:
        for stem in MONOGRAPH_LIGHT_PDFS:
            export_vector_pdf(args.out / f"{stem}.svg")
        print(f"Exported {len(MONOGRAPH_LIGHT_PDFS)} vector PDFs -> {args.out}")


if __name__ == "__main__":
    main()
