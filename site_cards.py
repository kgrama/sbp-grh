#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Shared card JSON directory loader for build_cards.py and hardware_runner.py."""
import json
import sys
from pathlib import Path


def load_card_dir(directory, glob_pat, sort_key=None):
    """Load card JSON files matching glob_pat from directory, sorted by sort_key."""
    cards = []
    for path in sorted(Path(directory).glob(glob_pat)):
        try:
            cards.append(json.loads(path.read_text(encoding="utf-8")))
        except json.JSONDecodeError as err:
            print(f"ERROR {path.name}: invalid JSON: {err}", file=sys.stderr)
    if sort_key is not None:
        cards.sort(key=sort_key)
    return cards
