#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render website-theme-matched 4-width (8/16/32/64-bit) mathlib triad charts (light+dark SVGs + vector PDFs)."""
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
        "shade": "#e5e9ef",
        "grid": "#dfe3e8",
        "axis": "#9aa5b1",
        "text": "#191919",
        "muted": "#5b616a",
        "colors": {
            "sbp_plastic": "#0284c7",
            "sbp_2": "#0f766e",
            "sbp_10": "#0f766e",
            "sbp_e": "#166534",
            "cfloat": "#228b22",
            "posit": "#d62728",
            "bposit": "#e87e7e",
            "takum": "#7e3af2",
            "takum_log": "#a78bfa",
            "lns": "#c25b86",
            "fixpnt": "#7c4a38",
            "bfloat16": "#0891b2",
            "ieee": "#1d4ed8",
        },
    },
    "dark": {
        "suffix": "_dark",
        "bg": "#161920",
        "panel": "#0c0e12",
        "shade": "#1c222d",
        "grid": "#2c323c",
        "axis": "#5a6475",
        "text": "#eef1f5",
        "muted": "#9ba3b0",
        "colors": {
            "sbp_plastic": "#38bdf8",
            "sbp_2": "#2dd4bf",
            "sbp_10": "#2dd4bf",
            "sbp_e": "#34d399",
            "cfloat": "#4ade80",
            "posit": "#f87171",
            "bposit": "#fca5a5",
            "takum": "#a78bfa",
            "takum_log": "#c4b5fd",
            "lns": "#f472b6",
            "fixpnt": "#bca08e",
            "bfloat16": "#22d3ee",
            "ieee": "#60a5fa",
        },
    },
}


def series_color_key(name: str) -> str:
    if name.startswith("SBP"):
        if "plastic" in name:
            return "sbp_plastic"
        if "base 10" in name:
            return "sbp_10"
        if "base 2" in name:
            return "sbp_2"
        return "sbp_e"
    if name.startswith("cfloat"):
        return "cfloat"
    if name.startswith("bposit"):
        return "bposit"
    if name.startswith("posit"):
        return "posit"
    if name.startswith("takum_log"):
        return "takum_log"
    if name.startswith("takum"):
        return "takum"
    if name.startswith("lns"):
        return "lns"
    if name.startswith("fixpnt"):
        return "fixpnt"
    if name.startswith("bfloat16"):
        return "bfloat16"
    return "ieee"


def nice_ticks(lo: float, hi: float, max_ticks: int = 6) -> list[float]:
    span = max(hi - lo, 1e-9)
    raw = span / max(max_ticks - 1, 1)
    mag = 10.0 ** math.floor(math.log10(raw))
    for mult in (1.0, 2.0, 2.5, 5.0, 10.0):
        step = mult * mag
        if span / step <= max_ticks:
            break
    start = math.ceil(lo / step - 1e-9) * step
    ticks = []
    v = start
    while v <= hi + step * 1e-6:
        ticks.append(0.0 if abs(v) < 1e-9 else v)
        v += step
    return ticks


def fmt_tick(v: float) -> str:
    if abs(v) >= 100 or abs(v - round(v)) < 1e-6:
        return f"{int(round(v))}"
    return f"{v:.1f}"


def compute_bounds(series: list[dict], xk: str, yk: str, pad_y: float = 0.08):
    xs, ys = [], []
    for s in series:
        for x, y in zip(s[xk], s[yk]):
            if x is not None and math.isfinite(x):
                xs.append(x)
            if y is not None and math.isfinite(y):
                ys.append(y)
    if not xs:
        return 0.0, 1.0, 0.0, 1.0
    xlo, xhi = min(xs), max(xs)
    if xlo == xhi:
        xlo -= 1.0
        xhi += 1.0
    ylo, yhi = min(ys), max(ys)
    if ylo == yhi:
        ylo -= 0.5
        yhi += 0.5
    dy = (yhi - ylo) * pad_y
    return xlo, xhi, max(0.0, ylo - dy), yhi + dy


def draw_panel_frame(parts, px, py, pw, ph, title, xlabel, ylabel, xlo, xhi, ylo, yhi, theme,
                     shade_x=None, shade_label=None):
    panel, grid, axis, text, muted = theme["panel"], theme["grid"], theme["axis"], theme["text"], theme["muted"]
    parts.append(f'<rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}" rx="4" fill="{panel}" stroke="{grid}" stroke-width="1"/>')
    if shade_x is not None:
        slo, shi = shade_x
        sx0 = px + max(0.0, min(1.0, (slo - xlo) / (xhi - xlo))) * pw
        sx1 = px + max(0.0, min(1.0, (shi - xlo) / (xhi - xlo))) * pw
        if sx1 > sx0:
            parts.append(f'<rect x="{sx0:.1f}" y="{py:.1f}" width="{sx1 - sx0:.1f}" height="{ph:.1f}" fill="{theme["shade"]}" opacity="0.85"/>')
            if shade_label:
                parts.append(f'<text x="{px + pw - 8:.1f}" y="{py + 16:.1f}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="9.5" text-anchor="end">{html.escape(shade_label)}</text>')
    for xt in nice_ticks(xlo, xhi, 6):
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
    parts.append(f'<text x="{px - 38:.1f}" y="{py + ph / 2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle" transform="rotate(-90 {px - 38:.1f} {py + ph / 2:.1f})">{html.escape(ylabel)}</text>')


def draw_series_lines(parts, clip_id, px, py, pw, ph, series, xk, yk, xlo, xhi, ylo, yhi, theme, dots=False):
    parts.append(f'<defs><clipPath id="{clip_id}"><rect x="{px:.1f}" y="{py:.1f}" width="{pw:.1f}" height="{ph:.1f}"/></clipPath></defs>')
    parts.append(f'<g clip-path="url(#{clip_id})">')
    # Draw baselines first so SBP curves sit cleanly on top
    ordered = sorted(series, key=lambda s: 1 if s["is_sbp"] else 0)
    for s in ordered:
        color = theme["colors"][series_color_key(s["name"])]
        sw = 2.4 if s["is_sbp"] else 1.55
        op = 1.0 if s["is_sbp"] else 0.90
        segs, cur, pts = [], [], []
        for x, y in zip(s[xk], s[yk]):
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
            parts.append(
                f'<polyline fill="none" stroke="{color}" stroke-width="{sw}" stroke-opacity="{op}" '
                f'stroke-linejoin="round" stroke-linecap="round" points="{" ".join(seg)}"/>'
            )
        if dots:
            r = 2.1 if s["is_sbp"] else 1.65
            for sx, sy in pts:
                parts.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="{r}" fill="{color}" fill-opacity="{op}"/>')
    parts.append("</g>")


def render_class(cls_data: dict, theme: dict, out_dir: Path, make_pdf: bool) -> None:
    w = cls_data["width"]
    lo2 = cls_data["lo_pow2"]
    hi2 = cls_data["hi_pow2"]
    dlo = cls_data["domain_lo_log10"]
    dhi = cls_data["domain_hi_log10"]
    series = cls_data["series"]

    W, H = 1400, 840
    bg, grid, axis, text, muted = theme["bg"], theme["grid"], theme["axis"], theme["text"], theme["muted"]
    panel = theme["panel"]
    pw, ph = 378.0, 296.0
    xs_col = [74.0, 524.0, 974.0]
    ys_row = [86.0, 466.0]

    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        f'<rect width="{W}" height="{H}" fill="{bg}"/>',
        f'<text x="{W / 2:.1f}" y="38" fill="{text}" font-family="{FONT_FAMILY}" font-size="20" font-weight="700" text-anchor="middle">'
        f'{w}-bit class: sqrt, exp and log on the domain 2^{lo2:.1f} .. 2^{hi2:.1f}, every type spending {w} bits (SBP strict k=1)</text>',
    ]

    # Panel (0, 0): precision across the range
    xlo, xhi, ylo, yhi = compute_bounds(series, "prec_x", "prec_y", pad_y=0.08)
    yhi += (yhi - ylo) * 0.10
    draw_panel_frame(parts, xs_col[0], ys_row[0], pw, ph,
                     "precision across the range", "log10 of the value", "digits of v / (0.5 ulp)",
                     xlo, xhi, ylo, yhi, theme, shade_x=(dlo, dhi), shade_label="shaded: the class domain")
    draw_series_lines(parts, f"cp_p_{w}", xs_col[0], ys_row[0], pw, ph, series, "prec_x", "prec_y", xlo, xhi, ylo, yhi, theme, dots=False)

    # Panel (0, 1): sqrt(x)
    xlo, xhi, ylo, yhi = compute_bounds(series, "sqrt_x", "sqrt_y", pad_y=0.08)
    draw_panel_frame(parts, xs_col[1], ys_row[0], pw, ph,
                     "sqrt(x) on the class domain", "log10 x", "worst digits of accuracy in the bin",
                     xlo, xhi, ylo, yhi, theme)
    draw_series_lines(parts, f"cp_s_{w}", xs_col[1], ys_row[0], pw, ph, series, "sqrt_x", "sqrt_y", xlo, xhi, ylo, yhi, theme, dots=True)

    # Panel (0, 2): exp(x)
    xlo, xhi, ylo, yhi = compute_bounds(series, "exp_x", "exp_y", pad_y=0.08)
    draw_panel_frame(parts, xs_col[2], ys_row[0], pw, ph,
                     "exp(x) on the class domain", "x", "worst digits of accuracy in the bin",
                     xlo, xhi, ylo, yhi, theme)
    draw_series_lines(parts, f"cp_e_{w}", xs_col[2], ys_row[0], pw, ph, series, "exp_x", "exp_y", xlo, xhi, ylo, yhi, theme, dots=True)

    # Panel (1, 0): log(x)
    xlo, xhi, ylo, yhi = compute_bounds(series, "log_x", "log_y", pad_y=0.08)
    draw_panel_frame(parts, xs_col[0], ys_row[1], pw, ph,
                     "log(x) on the class domain", "log10 x", "worst digits of accuracy in the bin",
                     xlo, xhi, ylo, yhi, theme)
    draw_series_lines(parts, f"cp_l_{w}", xs_col[0], ys_row[1], pw, ph, series, "log_x", "log_y", xlo, xhi, ylo, yhi, theme, dots=True)

    # Panel (1, 1): accuracy against cost (log10 evals/sec vs median digits)
    cpx, cpy = xs_col[1], ys_row[1]
    pts_eps, pts_med = [], []
    for s in series:
        c = s["cost"]
        for ok in ("sqrt", "exp", "log"):
            ev, mv = c.get(f"{ok}_eps"), c.get(f"{ok}_med")
            if ev and mv and ev > 0 and math.isfinite(mv):
                pts_eps.append(math.log10(ev))
                pts_med.append(mv)
    cx_lo = math.floor(min(pts_eps) * 2) / 2 - 0.15 if pts_eps else 5.0
    cx_hi = math.ceil(max(pts_eps) * 2) / 2 + 0.15 if pts_eps else 9.0
    cy_lo = min(pts_med) if pts_med else 0.0
    cy_hi = max(pts_med) if pts_med else 5.0
    cdy = max((cy_hi - cy_lo) * 0.12, 0.2)
    cy_lo = max(0.0, cy_lo - cdy)
    cy_hi = cy_hi + cdy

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
    parts.append(f'<text x="{cpx + pw / 2:.1f}" y="{cpy - 9:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="13" font-weight="600" text-anchor="middle">accuracy against cost (o sqrt, s exp, ^ log)</text>')
    parts.append(f'<text x="{cpx + pw / 2:.1f}" y="{cpy + ph + 33:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle">evaluations per second (higher is faster)</text>')
    parts.append(f'<text x="{cpx - 38:.1f}" y="{cpy + ph / 2:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11" text-anchor="middle" transform="rotate(-90 {cpx - 38:.1f} {cpy + ph / 2:.1f})">median digits of accuracy</text>')

    parts.append(f'<defs><clipPath id="cp_c_{w}"><rect x="{cpx:.1f}" y="{cpy:.1f}" width="{pw:.1f}" height="{ph:.1f}"/></clipPath></defs>')
    parts.append(f'<g clip-path="url(#cp_c_{w})">')
    labels = []
    for s in series:
        color = theme["colors"][series_color_key(s["name"])]
        c = s["cost"]
        r = 5.0 if s["is_sbp"] else 4.0
        anchor_pt = None
        for ok in ("sqrt", "exp", "log"):
            ev, mv = c.get(f"{ok}_eps"), c.get(f"{ok}_med")
            if not (ev and mv and ev > 0 and math.isfinite(mv)):
                continue
            sx = cpx + (math.log10(ev) - cx_lo) / (cx_hi - cx_lo) * pw
            sy = cpy + (cy_hi - mv) / (cy_hi - cy_lo) * ph
            if ok == "sqrt":
                parts.append(f'<circle cx="{sx:.1f}" cy="{sy:.1f}" r="{r:.1f}" fill="{color}" stroke="{panel}" stroke-width="0.7"/>')
            elif ok == "exp":
                parts.append(f'<rect x="{sx - r:.1f}" y="{sy - r:.1f}" width="{2 * r:.1f}" height="{2 * r:.1f}" fill="{color}" stroke="{panel}" stroke-width="0.7"/>')
            else:
                pts_t = f"{sx:.1f},{sy - r * 1.15:.1f} {sx - r * 1.05:.1f},{sy + r * 0.9:.1f} {sx + r * 1.05:.1f},{sy + r * 0.9:.1f}"
                parts.append(f'<polygon points="{pts_t}" fill="{color}" stroke="{panel}" stroke-width="0.7"/>')
            if anchor_pt is None:
                anchor_pt = (sx, sy)
        if anchor_pt is not None:
            labels.append([anchor_pt[0], anchor_pt[1], s["name"], color, s["is_sbp"]])

    # Collision-avoidance nudging for scatter labels
    labels.sort(key=lambda it: it[1])
    placed = []
    for sx, sy, nm, col, is_sbp in labels:
        lx = sx + 6.0
        anchor = "start"
        est_w = len(nm) * 4.9
        if lx + est_w > cpx + pw - 6.0:
            lx = sx - 6.0
            anchor = "end"
        ly = sy - 3.0
        for px0, py0, anc0, w0 in placed:
            if abs(ly - py0) < 12.5:
                ax0 = px0 if anc0 == "start" else (px0 - w0)
                bx0 = px0 + w0 if anc0 == "start" else px0
                ax1 = lx if anchor == "start" else (lx - est_w)
                bx1 = lx + est_w if anchor == "start" else lx
                if max(ax0, ax1) < min(bx0, bx1) + 5.0:
                    ly = py0 + 12.8
        ly = max(cpy + 12.0, min(cpy + ph - 6.0, ly))
        placed.append((lx, ly, anchor, est_w))
        fw = "700" if is_sbp else "500"
        parts.append(
            f'<text x="{lx:.1f}" y="{ly:.1f}" fill="{col}" font-family="{FONT_FAMILY}" '
            f'font-size="8.2" font-weight="{fw}" text-anchor="{anchor}" '
            f'stroke="{panel}" stroke-width="2.6" paint-order="stroke">{html.escape(nm)}</text>'
        )
    parts.append("</g>")

    # Panel (1, 2): Legend
    lgx, lgy = xs_col[2] + 36.0, ys_row[1] + 24.0
    row_h = min(24.0, (ph - 44.0) / max(len(series), 1))
    parts.append(f'<text x="{lgx:.1f}" y="{lgy - 6:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="12" font-weight="700">Number System ({w}-bit)</text>')
    for idx, s in enumerate(series):
        col = theme["colors"][series_color_key(s["name"])]
        yy = lgy + 18.0 + idx * row_h
        sw = 2.8 if s["is_sbp"] else 1.8
        fw = "700" if s["is_sbp"] else "400"
        parts.append(f'<line x1="{lgx:.1f}" y1="{yy - 4:.1f}" x2="{lgx + 28:.1f}" y2="{yy - 4:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        parts.append(f'<text x="{lgx + 36:.1f}" y="{yy:.1f}" fill="{text}" font-family="{FONT_FAMILY}" font-size="11.2" font-weight="{fw}">{html.escape(s["name"])}</text>')

    parts.append(
        f'<text x="{W / 2:.1f}" y="{H - 12}" fill="{muted}" font-family="{FONT_FAMILY}" font-size="10.5" text-anchor="middle">'
        f'Computed inside stillwater/universal:latest (GCC 13.3.0, -O3 -march=native) against 113-bit __float128 reference. '
        f'SBP sqrt is a 1-bit displacement shift; SBP log avoids cancellation near x = 1.</text>'
    )
    parts.append("</svg>")

    out_svg = out_dir / f"triad_width_{w}{theme['suffix']}.svg"
    out_svg.write_text("\n".join(parts), encoding="utf-8")
    if make_pdf:
        subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(out_svg.with_suffix(".pdf")), str(out_svg)], check=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True, help="Path to triad_data.json")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output directory")
    parser.add_argument("--no-pdf", action="store_true", help="Skip vector PDF export")
    args = parser.parse_args()

    data = json.loads(args.data.read_text(encoding="utf-8"))
    args.out.mkdir(parents=True, exist_ok=True)
    for key in ("w8", "w16", "w32", "w64"):
        for tname, theme in THEMES.items():
            render_class(data[key], theme, args.out, make_pdf=(tname == "light" and not args.no_pdf))
    print(f"Rendered 8 triad SVGs + {0 if args.no_pdf else 4} vector PDFs -> {args.out}")


if __name__ == "__main__":
    main()
