# -*- coding: utf-8 -*-
"""versions.json を作り直す(同じフォルダの shoko_loop.py / folder_swap.py から)"""
import hashlib, json, os, re
d = os.path.dirname(os.path.abspath(__file__))
out = {}
for name, pat in (("shoko_loop", r'APP_VERSION\s*=\s*"([^"]+)"'), ("folder_swap", r'FS_VERSION\s*=\s*"([^"]+)"')):
    b = open(os.path.join(d, name + ".py"), "rb").read()
    out[name] = {"version": re.search(pat, b.decode("utf-8")).group(1), "sha256": hashlib.sha256(b).hexdigest()}
json.dump(out, open(os.path.join(d, "versions.json"), "w"), indent=1)
print(out)
