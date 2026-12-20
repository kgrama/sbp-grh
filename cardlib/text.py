# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Convert card prose ($math$, $$display$$, `code`) to HTML or LaTeX."""
import html
import re

SEG = re.compile(r"(\$\$.+?\$\$|\$.+?\$|`[^`]+`)", re.S)
TEX_ESC = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "#": r"\#", "_": r"\_\allowbreak{}",
           "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
           "<": r"\textless{}", ">": r"\textgreater{}"}
UNI_TEX = {"–": "--", "—": "---", "‘": "`", "’": "'", "“": "``",
           "”": "''", "→": r"$\to$", "≤": r"$\le$", "≥": r"$\ge$",
           "≠": r"$\ne$", "…": r"\ldots{}", "·": r"$\cdot$"}


def tex_escape(s):
    """Escape plain text for LaTeX."""
    out = "".join(TEX_ESC.get(c, c) for c in s)
    return "".join(UNI_TEX.get(c, c) for c in out)


def to_html(s):
    """Prose to HTML; math is left for KaTeX auto-render."""
    parts = []
    for seg in SEG.split(s or ""):
        if seg.startswith("`") and seg.endswith("`") and len(seg) > 1:
            parts.append(f"<code>{html.escape(seg[1:-1])}</code>")
        else:
            parts.append(html.escape(seg, quote=False))
    return "".join(parts)


def to_tex(s):
    """Prose to LaTeX."""
    parts = []
    for seg in SEG.split(s or ""):
        if seg.startswith("$$"):
            parts.append(r"\[" + seg[2:-2] + r"\]")
        elif seg.startswith("$") and seg.endswith("$") and len(seg) > 1:
            parts.append(seg)
        elif seg.startswith("`") and seg.endswith("`") and len(seg) > 1:
            parts.append(r"\texttt{" + tex_escape(seg[1:-1]).replace("'", r"\textquotesingle{}") + "}")
        else:
            parts.append(tex_escape(seg))
    return "".join(parts)


def lint(s):
    """Return a list of problems in a prose field."""
    probs = []
    if (s or "").count("`") % 2:
        probs.append("odd number of backticks")
    rest = re.sub(r"\$\$.+?\$\$", "", s or "", flags=re.S)
    if rest.count("$") % 2:
        probs.append("unbalanced $")
    if re.search(r"<[a-zA-Z/]", SEG.sub("", s or "")):
        probs.append("HTML-like tag in text")
    return probs
