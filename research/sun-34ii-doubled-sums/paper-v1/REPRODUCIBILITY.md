# Reproducing version 1

This project supplies an English LaTeX preprint, an exact integer-certificate
replay, and an audit of an earlier Lean build. These are three different
checks. The steps below never compile Lean or launch a remote build session.

## Recompile the preprint

First verify the distributed files as described below. Then build from a
working copy of paper-v1 using Tectonic 0.17.0 (preferred), or a reasonably
current TeX Live with latexmk or pdfLaTeX. The Tectonic engine may need to
fetch its standard TeX bundles on its first run. The project sends no
manuscript data to a compilation service.

~~~sh
bash ./compile.sh
~~~

~~~powershell
.\compile.ps1
~~~

Either entry point accepts a TECTONIC environment override. Both use a
temporary build directory, reject LaTeX errors, undefined references,
overfull horizontal or vertical boxes, and missing characters, and only
then replace main.pdf. The audited Bash and PowerShell runs produced
identical 13-page PDFs with Tectonic 0.17.0. PowerShell 7.7.1 was run on
Linux; this is not a separate Windows execution. Package and engine
variants can produce nonidentical PDF bytes even with no layout changes,
so verify the distributed copy before compiling if byte-for-byte
integrity matters. For a visual check use pdftoppm -png and inspect each
page; PNGs and intermediate compiler files are not release files.

## One-command integrity and Lean receipt check

Use Python 3.10 or newer, without -O or PYTHONOPTIMIZE. From paper-v1 in
the repository run:

~~~sh
python3 -B verify_v1.py
python3 -B verify_v1.py --replay
~~~

On Windows, use python in place of python3 if that is how Python is
installed. SHA256SUMS.txt covers every other delivered file under
paper-v1. Do not run the verifier from a copy with added build artefacts
in that directory. The source and receipt data are in the parent directory;
use --lean-root to supply a different directory with that layout.

The verifier checks the inventory of exactly 100 Lean sources against
both the LF source manifest in evidence and the historical
LEAN_SHA256SUMS.txt. In the Git checkout 96 already have the historical
byte representation. To recover the digests for the other four,
use CRLF on every line of CubeCertificates.lean, and only on the last
line of C34FiniteLopsided.lean, C34PermutationCoupling.lean and
C34RainbowMatching.lean. This is performed in memory; it changes no
Lean files. Similarly the full clean_cloud.log has a checked LF digest
and an exact historical CRLF digest. The verifier checks the summary,
the 100 distinct module records, the order of the 100 passes and the
87 unique axiom lines against the source directive counts. It rejects
any nonstandard axiom, and checks the observed split of 83 full
standard dependency lists, three two-axiom lists and one one-axiom list.

The allowlisted public archive contains a sanitized transcript rather
than the raw private build log. In the extracted archive use:

~~~sh
cd paper-v1
python3 -B verify_v1.py --public-receipt --replay
~~~

This mode checks the exact sanitized receipt, all 100 sources, the
summary and the 87 axiom lines, but cannot authenticate the raw
private log by bytes. Repository mode does authenticate the full
historical digest. No new kernel check is run in either mode.
The archived build used Lean 4.33.1 with the project object cache
empty and the preinstalled Lean and Mathlib retained.

## Exact finite checks and optional regeneration

The --replay switch verifies both universal integer certificates,
checks the four size-four tamper tests, and reruns the independent
cube, local-obstruction, mixed-witness, periodicity and resampled
witness checks. It works on temporary copies so the distributed
test fixtures remain unchanged. The size-five certificate is stored
as evidence/n5_integer_proof.json.gz; its uncompressed size and
SHA-256 are checked before invoking the independent integer checker.
The checker trusts neither the C++ search nor the packer's
row reduction. Size five is not a Lean instance.

To regenerate instead of just replaying, copy the contents of
evidence/replay to a clean writable directory and run there. These
commands require Python and, for the size-five generator only, a C++17
compiler. The generator is allowed to time out; a status or an exit code
alone is not an exact certificate.

~~~sh
python3 -B symbolic.py --n 4 --seconds 120 --prefix n4_replay
python3 -B pack_certificate.py n4_replay
python3 -B check_certificate.py n4_replay_integer_proof.json
g++ -O3 -std=c++17 symbolic5.cpp -o symbolic5
./symbolic5 600 100000 n5c
test -s n5c_certificate.json
python3 -B pack_certificate.py n5c
python3 -B check_certificate.py n5c_integer_proof.json
python3 -B r2_cube.py
python3 -B r2_cube_check.py
python3 -B r2_mixed_generate.py
python3 -B r2_mixed_verify.py
~~~

The clean Python logs are in evidence. The reported mixed witnesses
were verified from their saved permutations; the C++ witness search
was not rerun. Its stored positive witnesses do not measure the
frequency of uniquely feasible orientations in the full problem.

## Clean upload inventory

The recommended layout for the optional code-and-evidence ZIP is
specified in RELEASE_FILE_LIST.md. To build it locally from the
repository, run verify_v1.py first, then:

~~~sh
python3 -B make_release_zip.py ../sun-34ii-v1-code-and-evidence.zip
~~~

Choose a new output pathname outside paper-v1. The command creates a
local ZIP only. For the PDF as a separate deposit file, use the
unchanged main.pdf from the verified release. See
ZENODO_V1_RELEASE_NOTES.md for suggested deposit text and metadata.
