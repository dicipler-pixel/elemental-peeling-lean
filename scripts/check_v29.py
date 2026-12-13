"""Compare the local ionization table with the public VOTKP 2.9 source file."""
import csv
import hashlib
import io
import json
import gzip
import argparse
from fractions import Fraction
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

from extended_windows import ARCHIVE, DIGEST, require

URL = "https://zenodo.org/records/23340757/files/VOTKP_v2_9_Code_Proofs_Data_20261013.zip?download=1"
PACKAGE = "69afb06e81122fdbd0078678014483e4bd9acec4e68a7c77a4cd5bec0d39c97a"
MEMBER = ("VOTKP_v2_9_Code_Proofs_Data_20261013/work/data/"
          "nist_asd_ionization_energies_via_mendeleev_1.3.0.csv")
CSV_DIGEST = "792b70c9f825623b87e3e4ec009a2be8ff4dc3fed6ab8c73624a405f1fbbb3f8"


def compare(payload):
    require(hashlib.sha256(payload).hexdigest() == PACKAGE, "package digest")
    with ZipFile(io.BytesIO(payload)) as archive:
        source = archive.read(MEMBER)
    require(hashlib.sha256(source).hexdigest() == CSV_DIGEST, "CSV digest")
    require(hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() == DIGEST, "archive digest")
    with gzip.open(ARCHIVE) as f:
        data = json.load(f, parse_float=Fraction)["records"]
    indexed = {(r["Z"], t["q"]): t for r in data for t in r["thresholds"]}
    require(len(indexed) == sum(len(r["thresholds"]) for r in data), "duplicate local key")
    count = len(indexed)
    for row in csv.DictReader(io.StringIO(source.decode("utf-8-sig"))):
        key = int(row["Z"]), int(row["ion_charge"])
        require(key in indexed, f"unexpected or repeated {key}")
        t = indexed.pop(key)
        grade = "T" if row["theoretical"] == "1" else "S" if row["semi_empirical"] == "1" else "E"
        width = Fraction(row["uncertainty_eV"]) if row["uncertainty_eV"] else None
        observed = (Fraction(row["ionization_energy_eV"]), width, grade, row["nist_reference_keys"])
        expected = (t["IE_eV"], t["unc_eV"], t["grade"], t["references"])
        require(expected == observed, f"mismatch at {key}")
    require(not indexed and count == 5847, "incomplete coverage")
    print(count, "keys matched on energy, width, grade and reference")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip", nargs="?", type=Path, help="original ZIP for an offline check")
    args = parser.parse_args()
    if args.zip:
        compare(args.zip.read_bytes())
    else:
        with urlopen(URL, timeout=120) as response:
            compare(response.read(19_187_322))
