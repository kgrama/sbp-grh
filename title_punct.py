# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Cut a module header paragraph to its first sentence, using Aho-Corasick multi-pattern matching."""
import re

try:
    import ahocorasick
except ImportError:
    ahocorasick = None
    print("title_punct: pyahocorasick not installed, using the slower pure-Python matcher")

# Sentence and clause boundaries; the title ends at the first one outside brackets.
BOUNDARIES = [". ", "? ", "! ", "; ", ": ", " -- ", " — ", " 1. ", " 1) ", " (1) ", " (i) "]
# Abbreviations whose dot is not a sentence end.
ABBREVS = ["e.g. ", "i.e. ", "cf. ", "vs. ", "resp. ", "Thm. ", "Prop. ", "Lem. ", "Sec. ", "Ch. ", "eq. ", "No. "]
# Leading boilerplate removed before the title is cut.
PREFIXES = ["composition file. ", "composition file "]
# Lead-in labels at the start of a title; the colon that closes one is not a sentence end.
LABELS = ["Release item"]
PATTERN_SETS = (("b", BOUNDARIES), ("a", ABBREVS), ("p", PREFIXES), ("l", LABELS))
MIN_LEN = 24
MAX_LEN = 240


def _automaton():
    """Aho-Corasick automaton over all patterns, or None when the package is absent."""
    if ahocorasick is None:
        return None
    a = ahocorasick.Automaton()
    for kind, pats in PATTERN_SETS:
        for p in pats:
            a.add_word(p, (kind, p))
    a.make_automaton()
    return a


AUTOMATON = _automaton()


def matches(text):
    """All (start, kind, pattern) occurrences, overlapping, in text order."""
    if AUTOMATON is not None:
        return sorted((end - len(p) + 1, kind, p) for end, (kind, p) in AUTOMATON.iter(text))
    out = []
    for kind, pats in PATTERN_SETS:
        for p in pats:
            i = text.find(p)
            while i >= 0:
                out.append((i, kind, p))
                i = text.find(p, i + 1)
    return sorted(out)


def _bracket_depths(text):
    """Nesting depth of (), [], {} and backticks at each character index."""
    depth, tick, out = 0, False, []
    for ch in text:
        out.append(depth + tick)
        if ch == "`":
            tick = not tick
        elif ch in "([{":
            depth += 1
        elif ch in ")]}" and depth:
            depth -= 1
    return out


def _end_mark(title):
    """Ensure the title ends with one terminal punctuation mark."""
    title = title.rstrip(" ,;:-—")
    return title if title.endswith((".", "?", "!", "…")) else title + "."


def punctuate(text):
    """First sentence of a header paragraph, punctuated; long run-ons are cut at a word."""
    text = re.sub(r"\s+", " ", text).strip()
    for start, kind, p in matches(text):
        if kind == "p" and start == 0:
            text = text[len(p):].lstrip()
            break
    hits = matches(text)
    depth = _bracket_depths(text)
    abbrev, floor = set(), MIN_LEN
    for start, kind, p in hits:
        if kind == "a":
            abbrev.update(range(start, start + len(p)))
        elif kind == "l" and start == 0:
            colon = text.find(": ", len(p))
            floor = max(floor, colon + 2 + MIN_LEN) if colon >= 0 else floor
    for start, kind, p in hits:
        cut = start + (1 if p[0] in ".?!;:" else 0)
        if kind != "b" or cut < floor or depth[start] or ("." in p and start + p.find(".") in abbrev):
            continue
        return _end_mark(text[:cut].strip())
    if len(text) <= MAX_LEN:
        return _end_mark(text)
    return text[:MAX_LEN].rsplit(" ", 1)[0].rstrip(" ,;:") + "…"
