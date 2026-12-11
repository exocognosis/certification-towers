#!/usr/bin/env python3
"""Fail if any .lean file under the given directories uses sorry or native_decide outside comments."""
import pathlib, re, sys

def strip_comments(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j; continue
        if src[i] == '"':  # skip string literals
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)

bad = []
for root in sys.argv[1:]:
    for f in sorted(pathlib.Path(root).rglob("*.lean")):
        if ".lake" in f.parts:
            continue
        for n, line in enumerate(strip_comments(f.read_text()).splitlines(), 1):
            if re.search(r"\b(sorry|native_decide)\b", line):
                bad.append(f"{f}:{n}: {line.strip()}")
print("\n".join(bad) or "no sorry or native_decide outside comments")
sys.exit(1 if bad else 0)
