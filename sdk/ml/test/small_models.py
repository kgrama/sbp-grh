# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Writes the small models programs.sh runs: folders with config.json,
safetensors and a tokenizer, and their top-level files.

usage: small_models.py FOLDER
"""
import json
import os
import random
import struct
import sys

LM = """family tokens
arch small
size hidden = hidden
program
x = embed emb
n = rmsnorm x norm
q = rope n 2 100
a = attend q q n 2 2
m = linear a mix
y = add x m
output
l = head y out
end
"""

MOE = LM.replace("size hidden = hidden", "size hidden = hidden\nsize own = norm | 0").replace("m = linear a mix", """s = head a gate
s = route s 2 own
m = experts a s ex.*.down ex.*.gate ex.*.up""")

# Experts in the layers that have them, a matrix in the others.
MIXED = LM.replace("y = add x m", """y = add x m
repeat i 2
if {i}.ex.*.up
s = head y gate
s = route s 2 1
m = experts y s {i}.ex.*.down {i}.ex.*.gate {i}.ex.*.up
else
m = linear y {i}.mix
end
y = add y m
end""")

IMAGE = """family image
arch image
size train_steps = 10
size beta_start = 0.01
size beta_end = 0.02
program
x = image 4 4 3
t = timestep 4 0
e = linear t time
a = conv x kernel - 3 {stride} 1 1
y = add a e
end
"""


def write_model(path, config, tensors, tokenizer=None):
    """tensors: a name's shape and numbers."""
    os.makedirs(path, exist_ok=True)
    with open(os.path.join(path, "config.json"), "w", encoding="utf-8") as f:
        json.dump(config, f)
    if tokenizer:
        with open(os.path.join(path, "tokenizer.json"), "w", encoding="utf-8") as f:
            json.dump(tokenizer, f)
    header, data = {}, b""
    for name, (shape, x) in tensors.items():
        raw = struct.pack(f"<{len(x)}f", *x)
        header[name] = {"dtype": "F32", "shape": shape, "data_offsets": [len(data), len(data) + len(raw)]}
        data += raw
    text = json.dumps(header).encode()
    with open(os.path.join(path, "model.safetensors"), "wb") as f:
        f.write(struct.pack("<Q", len(text)) + text + data)


def noise(*shape):
    n = 1
    for d in shape:
        n *= d
    return list(shape), [random.gauss(0, 1) for _ in range(n)]


def write_text(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def main():
    out = sys.argv[1]
    random.seed(1)
    # The head has logits for a, b and c; d has none.
    tokenizer = {"pre_tokenizer": {"type": "ByteLevel"}, "added_tokens": [],
                 "model": {"vocab": {"a": 0, "b": 1, "c": 2, "d": 3}, "merges": []}}
    lm = {"emb": noise(4, 8), "norm": noise(8), "mix": noise(8, 8), "out": noise(3, 8)}
    write_model(os.path.join(out, "lm"), {"model_type": "small", "hidden": 8}, lm, tokenizer)
    moe = {**lm, "gate": noise(5, 8)}
    for e in range(5):
        moe.update({f"ex.{e}.down": noise(8, 11), f"ex.{e}.gate": noise(11, 8), f"ex.{e}.up": noise(11, 8)})
    write_model(os.path.join(out, "moe"), {"model_type": "small", "hidden": 8, "norm": True}, moe, tokenizer)
    mixed = {**lm, "gate": moe["gate"], "0.mix": noise(8, 8)}
    mixed.update({f"1.{name}": x for name, x in moe.items() if name.startswith("ex.")})
    write_model(os.path.join(out, "mixed"), {"model_type": "small", "hidden": 8}, mixed, tokenizer)
    del moe["ex.4.up"]
    write_model(os.path.join(out, "moe4"), {"model_type": "small", "hidden": 8}, moe, tokenizer)
    lm["mix"][1][5] = float("nan")
    write_model(os.path.join(out, "nan"), {"model_type": "small", "hidden": 8}, lm, tokenizer)
    image = {"time": noise(3, 4), "kernel": noise(3, 3, 3, 3)}
    write_model(os.path.join(out, "im"), {"model_type": "image"}, image)
    write_text(os.path.join(out, "lm.top"), LM)
    write_text(os.path.join(out, "moe.top"), MOE)
    write_text(os.path.join(out, "mixed.top"), MIXED)
    write_text(os.path.join(out, "im.top"), IMAGE.replace("{stride}", "1"))
    write_text(os.path.join(out, "shrink.top"), IMAGE.replace("{stride}", "2"))


if __name__ == "__main__":
    main()
