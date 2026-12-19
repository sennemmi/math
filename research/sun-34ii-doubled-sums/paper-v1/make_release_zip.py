#!/usr/bin/env python3
"""Build a local, sanitized, allowlisted research archive. Does not upload."""
from argparse import ArgumentParser
from pathlib import Path
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

sys.dont_write_bytecode = True
from verify_v1 import (PAPER, lean_receipt, lf, must, paper_integrity,
                       source_provenance)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new .zip pathname outside the paper directory")
    parser.add_argument("--lean-root", type=Path, default=PAPER.parent)
    parser.add_argument("--public-receipt", action="store_true")
    args = parser.parse_args()
    try:
        if not __debug__:
            raise ValueError("use an unoptimized Python interpreter")
        export = args.output.resolve()
        must(not export.exists() and export.suffix.lower() == ".zip", "use a new .zip path; keep the result outside paper-v1 for subsequent checks")
        paper = paper_integrity()
        counts = source_provenance(args.lean_root)
        lean_receipt(args.lean_root, counts, args.public_receipt)
        entries = {
            "LEAN_SHA256SUMS.txt": lf((args.lean_root / "LEAN_SHA256SUMS.txt").read_bytes()),
            "LEAN_VERIFICATION.md": paper["evidence/LEAN_PUBLIC_NOTES.md"].read_bytes(),
            "clean_cloud.log": paper["evidence/lean_receipt.txt"].read_bytes(),
        }
        for path in sorted((args.lean_root / "lean").glob("*.lean")):
            entries[f"lean/{path.name}"] = lf(path.read_bytes())
        for name, path in paper.items():
            entries[f"paper-v1/{name}"] = path.read_bytes()
        entries["paper-v1/SHA256SUMS.txt"] = (PAPER / "SHA256SUMS.txt").read_bytes()
        with ZipFile(export, "x", compression=ZIP_DEFLATED, compresslevel=6) as archive:
            for name, data in sorted(entries.items()):
                info = ZipInfo(name, date_time=(2026, 12, 19, 0, 0, 0))
                info.compress_type = ZIP_DEFLATED
                info.create_system = 3
                mode = 0o100755 if name == "paper-v1/compile.sh" else 0o100644
                info.external_attr = mode << 16
                archive.writestr(info, data, compresslevel=6)
        with ZipFile(export) as archive:
            must(archive.testzip() is None and set(archive.namelist()) == entries.keys(),
                 "archive failed readback")
        print(f"PASS clean ZIP: {len(entries)} files; no upload performed")
    except (ValueError, OSError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
