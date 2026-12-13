"""Recompute the full ionization archive, without interpolating missing charges."""

import argparse
import csv
import gzip
import hashlib
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "data/element_thresholds_20261011.json.gz"
DIGEST = "75e67478d9a22ef85fa2d3f6ac36ad2860c6f8f62215127c558438a2cb53f62c"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trace_wall(n):
    # W = 3 + 2 sqrt(2), W + 1/W = 6. Return W**n + W**(-n).
    a, b = 2, 6
    for _ in range(n):
        a, b = b, 6 * b - a
    return a


def beyond(value, limit):
    # On (1, infinity), v + 1/v is strictly increasing.
    x, y = value.numerator, value.denominator
    return x > y and x*x + y*y > limit*x*y


def gamma(p):
    return (p - 1) / (p + 1)


def windows(d):
    for q in sorted(d):
        j = q + 1
        while j in d:
            yield q, j
            j += 1


def interval(a, b):
    u, v = a["unc_eV"], b["unc_eV"]
    if u is None or v is None:
        return None
    x, y = a["IE_eV"], b["IE_eV"]
    require(0 <= u < x and 0 <= v < y, "invalid width")
    return (y-v)/(x+u), (y+v)/(x-u)


def audit():
    require(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == DIGEST, "archive changed")
    with gzip.open(ARCHIVE) as f:
        rows = json.load(f, parse_float=Fraction)["records"]
    with (ROOT / "data/H_to_At_thresholds.csv").open() as f:
        old = [r for r in csv.DictReader(f) if r["kind"] == "IE"]
    indexed = {(r["Z"], t["q"]): t for r in rows for t in r["thresholds"]}
    require(len(indexed) == sum(len(r["thresholds"]) for r in rows), "duplicate charge")
    require(len({r["Z"] for r in rows}) == len(rows), "duplicate element")
    for t in indexed.values():
        t["IE_eV"] = Fraction(t["IE_eV"])
        require(t["IE_eV"] > 0, "nonpositive energy")
    seen = set()
    for r in old:
        key = int(r["Z"]), int(r["k"])-1
        require(key not in seen, "duplicate CSV entry")
        seen.add(key)
        t = indexed[key]
        width = Fraction(r["uncertainty_eV"]) if r["uncertainty_eV"] else None
        require((t["IE_eV"], t["unc_eV"], t["grade"]) ==
                (Fraction(r["energy_eV"]), width, r["grade_or_status"]), str(key))
        if r["central_wall"]:
            ratio = indexed[key[0], key[1]+1]["IE_eV"] / t["IE_eV"]
            require(("outside" if beyond(ratio, 6) else "inside") == r["central_wall"],
                    f"CSV classification changed at {key}")
    require(seen == {k for k in indexed if k[0] <= 85}, "H to At coverage")

    # Fix the Li candidate in advance, then compare every window by exact powers.
    candidate = indexed[3, 2]["IE_eV"] / indexed[3, 0]["IE_eV"]
    powers = [candidate**n for n in range(119)]
    limits = [trace_wall(n) for n in range(119)]
    counts, grades, boxes, lengths = Counter(), Counter(), Counter(), Counter()
    inside, outside, nearest, ties, empty = [], [], {}, [], []
    repeat_boxes, straddles = Counter(), []
    for r in rows:
        s = r["symbol"]
        d = {t["q"]: t for t in r["thresholds"]}
        if not d:
            empty.append(s)
            continue
        charges = sorted(d)
        counts["breaks"] += sum(b != a+1 for a, b in zip(charges, charges[1:]))
        grades.update(t["grade"] for t in d.values())
        for q, j in windows(d):
            n = j-q
            lengths[n] += 1
            v = d[j]["IE_eV"] / d[q]["IE_eV"]
            require(v > 1, f"non-increasing {s} {q} {j}")
            out = beyond(v, limits[n])
            box = interval(d[q], d[j])
            family = "adjacent" if n == 1 else "longer"
            if box is None:
                status = "missing width"
            else:
                lo, hi = box
                status = ("outside" if beyond(lo, limits[n]) else
                          "straddles" if beyond(hi, limits[n]) else "inside")
            boxes[family + " " + status] += 1
            if status == "straddles":
                straddles.append([s, q, n, str(lo), str(hi)])
            if n >= 2:
                require(not out, f"outside at {s} {q} {j}")
                require(v*v <= powers[n], f"larger mean at {s} {q} {j}")
                if v*v == powers[n]:
                    ties.append([s, q, n])
            if n > 2:
                continue
            group = "".join(d[k]["grade"] for k in range(q, j+1))
            if n == 1:
                counts["old_pairs" if r["Z"] <= 85 else "added_pairs"] += 1
                counts["EE"] += group == "EE"
                require(gamma(v)**2 == (v+1/v-2)/(v+1/v+2), "disk identity")
                require(v*v+1/(v*v) == (v+1/v)**2-2, "trace identity")
                (outside if out else inside).append((v, s, q, group, status))
            else:
                p = d[q+1]["IE_eV"] / d[q]["IE_eV"]
                z = v / p
                require(gamma(v) == (gamma(p)+gamma(z))/(1+gamma(p)*gamma(z)), "composition")
                # z/p = E(q) E(q+2) / E(q+1)^2. The middle energy is shared.
                triple = [d[k] for k in range(q, j+1)]
                if any(t["unc_eV"] is None for t in triple):
                    possible = "missing width"
                else:
                    a, b, c = [t["IE_eV"]-t["unc_eV"] for t in triple]
                    x, y, h = [t["IE_eV"]+t["unc_eV"] for t in triple]
                    possible = "compatible" if a*c <= y*y and x*h >= b*b else "excluded"
                repeat_boxes["all " + possible] += 1
                if group == "EEE":
                    repeat_boxes["EEE " + possible] += 1
                counts["repeat"] += z == p
                counts["EEE"] += group == "EEE"
                for label in (["all", "EEE"] if group == "EEE" else ["all"]):
                    item = (abs(z/p-1), s, q, group)
                    nearest[label] = min(nearest.get(label, item), item)
    counts.update(entries=len(indexed), windows=sum(lengths.values()), outside=len(outside),
                  outside_EE=sum(x[3] == "EE" for x in outside))
    return dict(archive_sha256=DIGEST, counts=dict(counts), grades=dict(grades), empty=empty,
                uncertainty_boxes=dict(boxes), straddles=straddles,
                repeat_boxes=dict(repeat_boxes), li_product=str(candidate), maximizing=ties,
                outside=[[s, q, g, str(v), status] for v, s, q, g, status in sorted(outside)],
                largest_inside=list(map(str, max(inside))),
                closest_repeat={k: list(map(str, v)) for k, v in nearest.items()},
                lengths={str(k): v for k, v in sorted(lengths.items())})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare to published receipt")
    args = parser.parse_args()
    require(list(windows({0, 1, 3, 4})) == [(0, 1), (3, 4)], "gap control")
    require([trace_wall(i) for i in range(4)] == [2, 6, 34, 198], "recurrence")
    require(beyond(Fraction(6), 6) and not beyond(Fraction(5), 6)
            and not beyond(Fraction(1, 6), 6), "direction control")
    result = audit()
    if args.check:
        require(result == json.loads((ROOT / "data/extended_windows.json").read_text()),
                "receipt differs")
        print("Extended windows verified")
    else:
        print(json.dumps(result, indent=2))
