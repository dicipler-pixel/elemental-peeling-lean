# How far does a large removal ratio persist?

Jeromie Beasley · Zero Hour · 13 December 2026

**Eight adjacent jumps clear the disk boundary. No stretch of two or more consecutive jumps clears it on geometric average.** The unique maximum for those stretches is lithium from charge 0 through 2, about 4.76567 per jump. The comparison uses exact powers throughout.

This is a finite Python audit of the [archived thresholds](data/element_thresholds_20261011.json.gz). The existing [Lean archive](LoopWall/Archive.lean) covers a different finite set and uses the rounded ratio column. No theorem count changes here. The replay compares all 3,655 shared IE rows for energy, supplied width and grade using CSV k = q + 1, and checks their 3,570 adjacent central classifications. The 67 affinity comparisons in the earlier archive are a separate population.

## What went into the count

There are 5,847 entries in 110 populated element records, with 311 E, 919 semi-empirical S and 4,617 theoretical T labels. The eight records Rg through Og are empty. A break between two available charges ends a run. There are 23 such breaks. No interpolation or filling of empty rows is allowed. E is the archived grade. This is a mixed reference compilation, with no detector-level observations.

| Consecutive jumps | All windows | Central outside |
|---|---:|---:|
| One, H through At | 3,570 | 8 |
| One, additional rows | 2,144 | 0 |
| Two | 5,584 | 0 |
| Three | 5,462 | 0 |
| All lengths from two up | 183,770 | 0 |

The last row includes the preceding two rows. The eight single jumps start at Li 0, Be 1, B 2, C 3, Na 0, K 0, Rb 0 and Cs 0. The first four have grade ET. The last four have grade EE and are the only crossings in 156 EE pairs. Repeated use of the same energies makes these overlapping windows dependent.

## What changes when the widths come back

Treat each supplied plus or minus width as a sensitivity interval. No distribution, independence or joint confidence level is assumed. The smallest endpoint ratio uses a smaller final and larger initial energy. Intermediate energies cancel exactly in the product.

| Family | Entirely inside | Entirely outside | Straddles | Missing endpoint width |
|---|---:|---:|---:|---:|
| One jump | 5,682 | 8 | 1 | 23 |
| Two or more | 183,081 | 0 | 0 | 689 |

**Francium at charge zero is unresolved by this test.** Its first two central values are 4.0727411 and 22.4 eV. The supplied widths are 0.0000011 and 1.9 eV. The ratio runs from about 5.03346 to 5.96650, across the boundary 5.82843. Missing widths remain unclassified.

For repeated jumps the test is different. A, B, C are three consecutive energies. Exact equality requires AC = B². None of 5,584 central triples passes, but **3,035 permit equality** in the rectangular width model, 2,522 exclude it and 27 lack a width. Among the 84 EEE triples these counts are 3, 77 and 4. B occurs twice and must have the same value both times. Compatibility within a box gives no probability of equality. A single choice of energies need not satisfy different overlapping boxes at once.

## Why the calculation is exact

For a window of n jumps let v be the final energy divided by the first. All central jumps increase. With W = 3 + 2√2, the test v^(1/n) > W is equivalent to v + 1/v > L(n), where L(0) = 2, L(1) = 6 and L(n+2) = 6L(n+1) − L(n). The first two longer limits are 34 and 198. For the maximum compare v² to (20409059855 / 898619166)^n. That fraction is the lithium endpoint ratio. Only its own two-jump window reaches equality.

The disk coordinate g(v) = (v−1)/(v+1) obeys g(v)² = (v+1/v−2)/(v+1/v+2). The wall g² = 1/2 simply rewrites the same comparison for one jump. Many cutoffs between the largest inside and smallest outside reproduce the central labels. The archive cannot pick a unique physical constant, establish a stored photon or predict a lifetime.

## Replay from the repository root

    python3 scripts/extended_windows.py --check
    python3 scripts/check_extended.py

The first script pins the archive digest, tests gap and direction controls, and compares every field with the [receipt](data/extended_windows.json). Without the flag it prints the computed receipt. The second groups consecutive charges independently, converts decimal energies to integers and compares directly against powers in ℤ[√2]. It checks counts by length, crossing identities, width categories, straddles and overall repeat counts. Both use only the standard library and the same archive. Agreement checks the arithmetic, with no independent measurement implied.

AI assistance was used to write and run these checks. See [provenance](PROVENANCE.md) for the original archive.

## Independent source lookup

Run `python3 scripts/check_v29.py` to read the 19 MB [VOTKP 2.9 deposit](https://doi.org/10.5281/zenodo.23340757) directly, or supply the downloaded code ZIP as the only argument. This checks the archive and CSV hashes before matching each (Z, q) key once. All 5,847 entries agree exactly on energy, width including blanks, grade and NIST reference keys. The source is the October snapshot distributed through Mendeleev 1.3.0. Agreement establishes lineage within this snapshot. It supplies no new experimental replication.
