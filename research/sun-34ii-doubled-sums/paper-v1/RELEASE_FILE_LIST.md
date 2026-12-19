# Clean archive inventory

Suggested name: sun-34ii-v1-code-and-evidence.zip. Use the verified
paper-v1/main.pdf as the separate, directly readable preprint file.

The archive root should contain only:

- lean/: the 100 tracked Lean source files, with normalized LF line endings.
- LEAN_SHA256SUMS.txt: the historical source hash manifest, unchanged
  apart from line endings if applicable.
- clean_cloud.log: the release-safe extraction of the original pass,
  axiom and summary lines, copied from paper-v1/evidence/lean_receipt.txt.
- LEAN_VERIFICATION.md: the release-safe verification note copied from
  paper-v1/evidence/LEAN_PUBLIC_NOTES.md.
- paper-v1/: the complete SHA256SUMS.txt inventory plus the manifest
  itself, including the PDF, LaTeX sources, compilation entry points,
  verification and packaging scripts, clean Python scripts, verified
  fixtures, replay outputs, the compressed size-five proof and notes.

Do not include root-level .exe or .obj files, individual *_cloud.log
files, raw operational reports or logs, other projects, build caches,
temporary images, virtual environments, editor state, Git metadata,
or credentials. Do not substitute the original full build log or
original internal verification note for the two release-safe copies;
the originals contain environment details. The original full log
and source manifest are checked in repository mode before the script
creates these clean public copies. Receipt-only mode in the ZIP
explicitly does not claim a raw full-log digest check.

The ZIP is optional, local, and regenerable using make_release_zip.py.
Creating it does not upload the archive or change a publication record.
