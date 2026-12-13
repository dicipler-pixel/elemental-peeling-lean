"""Independent enumerator with integer energies and a recurrence in Z[sqrt(2)]."""

import gzip
import json
from collections import Counter
from decimal import Decimal
from itertools import combinations, groupby
from pathlib import Path


def check():
    root = Path(__file__).resolve().parents[1] / "data"
    result = json.loads((root / "extended_windows.json").read_text())
    with gzip.open(root / "element_thresholds_20261011.json.gz") as f:
        rows = json.load(f, parse_float=Decimal)["records"]
    # (3 + 2 sqrt(2))^n = a + b sqrt(2). Compare x/y by the sign of
    # x-a*y, then square only when positive. No reciprocal or trace.
    wall = [(1, 0)]
    for _ in range(118):
        a, b = wall[-1]
        wall.append((3*a + 4*b, 2*a + 3*b))

    def above(x, y, n):
        a, b = wall[n]
        d = x-a*y
        return d > 0 and d*d > 2*b*b*y*y

    lengths, status, repeat = Counter(), Counter(), Counter()
    hits, straddles = [], []
    for r in rows:
        entries = sorted(r["thresholds"], key=lambda t: t["q"])
        scale = 10**max([0] + [-Decimal(t[k]).as_tuple().exponent for t in entries
                              for k in ("IE_eV", "unc_eV") if t[k] is not None])
        e = {t["q"]: int(scale*t["IE_eV"]) for t in entries}
        u = {t["q"]: None if t["unc_eV"] is None else int(scale*t["unc_eV"]) for t in entries}
        for _, run in groupby(enumerate(e), key=lambda pair: pair[1]-pair[0]):
            for i, j in combinations([q for _, q in run], 2):
                n = j-i
                lengths[str(n)] += 1
                if above(e[j], e[i], n):
                    hits.append((r["symbol"], i, n))
                label = "adjacent " if n == 1 else "longer "
                if u[i] is None or u[j] is None:
                    status[label + "missing width"] += 1
                elif above(e[j]-u[j], e[i]+u[i], n):
                    status[label + "outside"] += 1
                elif above(e[j]+u[j], e[i]-u[i], n):
                    status[label + "straddles"] += 1
                    straddles.append([r["symbol"], i, n])
                else:
                    status[label + "inside"] += 1
                if n == 2:
                    k = i+1
                    if e[i]*e[j] == e[k]**2:
                        raise ValueError("exact repeat")
                    if None in (u[i], u[k], u[j]):
                        repeat["all missing width"] += 1
                    elif ((e[k]-u[k])**2 > (e[i]+u[i])*(e[j]+u[j]) or
                          (e[k]+u[k])**2 < (e[i]-u[i])*(e[j]-u[j])):
                        repeat["all excluded"] += 1
                    else:
                        repeat["all compatible"] += 1
    comparisons = {
        "lengths": lengths == result["lengths"],
        "boxes": status == result["uncertainty_boxes"],
        "outside": sorted(hits) == sorted((s, q, 1) for s, q, *_ in result["outside"]),
        "straddles": straddles == [item[:3] for item in result["straddles"]],
        "repeats": repeat == {k: v for k, v in result["repeat_boxes"].items() if k.startswith("all ")},
    }
    for name, ok in comparisons.items():
        if not ok:
            raise ValueError(name)
    print("Independent integer replay passed", sum(lengths.values()), "windows")


if __name__ == "__main__":
    check()
