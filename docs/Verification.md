# Verification and reproduction

[Challenge.lean](../Challenge.lean) provides the independent specification,
and [Toth.Publication](../Toth/Publication.lean) is the proof entry point
(importing [Solution](../Solution.lean), which proves the infinite-volume
plane theorem). [comparator.json](../comparator.json) specifies the four
target declarations below, together with all definitions appearing in their
types.

| Target | Independent declaration | Proof |
| --- | --- | --- |
| `Toth.no_infinite_cycles` | [Plane](../Challenge.lean#L154) | [Solution](../Solution.lean#L1397) |
| `Toth.ioffe_toth_eq10` | [Ranked fractions](../Challenge.lean#L262) | [Equation (10)](../Toth/Publication.lean#L477) |
| `Toth.vanishing_long_cycle_mass` | [Moving cutoff](../Challenge.lean#L264) | [Long-cycle mass](../Toth/Publication.lean#L459) |
| `Toth.model_faithfulness` | [Model](../Challenge.lean#L266) | [Clocks, geometry, and permutations](../Toth/Publication.lean#L501) |

The [plane result](../Challenge.lean#L144) takes the torus side length
$L + 3$ to infinity through all integers $\ge 3$ at each fixed cutoff $a$,
and then sends $a \to \infty$ in the plane. The
[moving-cutoff argument](../Toth/Publication.lean#L396) reduces any diverging
cutoff sequence to fixed cutoffs by monotonicity, and the
[ranked-cycle statement](../Challenge.lean#L222) covers time zero, every
positive rank $i \ge 1$, and the event $p_i \ge \varepsilon$ (with a
non-strict inequality).

[Verification log](verified.txt) · [README](../README.md) ·
[Comparator configuration](../comparator.json)

## Checked inputs

| Component | Checked value |
| --- | --- |
| [Lean](../lean-toolchain) | `leanprover/lean4:v4.36.0`, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Mathlib](../lake-manifest.json) | `v4.36.0`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [Lake project](../lakefile.toml) | Nine dependency checkouts at their pinned revisions |
| [Challenge](../Challenge.lean) | Mathlib only, 268 lines, 11,997 bytes |
| [Proof](../Toth/Publication.lean) | 587 modules under `Toth/` and the `Solution` module |
| Axiom queries | 144 public theorems, including the 141 in [Axioms.lean](../Axioms.lean), and 9 separate restatements |

Each of the four independent theorem statements in `Challenge.lean` contains
a single intentional `by sorry` placeholder, producing expected warnings at
lines 154, 262, 264, and 266. The [proof model](../Toth/Model.lean) and its
[torus definitions](../Toth/Publication.lean#L25) are defined independently
of `Challenge.lean`; no proof module imports `Challenge.lean`, introduces a
custom axiom, or relies on compiler-trusted evaluation (such as
`native_decide`).

## Reproduce the checks

Start from a clean checkout with Git, Bash, `elan`, and Python 3.10 or newer
installed, and run all commands from the repository root. The manifest check
relies only on the Python standard library and can be run offline before
fetching Lean dependencies.

```sh
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
LEAN_NUM_THREADS=1 lake exe cache get
```

Starting with no pre-existing project build directory, the timed runs below
used local copies of the pinned dependencies and their Mathlib cache and were
executed on this checkout in the order shown. On macOS, prefix each command
with `/usr/bin/time -l` to record the same timing and memory metrics.

```sh
./scripts/compare.sh
./scripts/verify.sh
```

### Comparing the statement with the proof

[scripts/compare.sh](../scripts/compare.sh) validates the committed
[comparator.json](../comparator.json) (which contains no `external_kernels`
field) and writes a temporary JSON configuration that
[adds a single external checker](../scripts/compare.sh#L30),
`con-ron --jobs=2 --verified`, removing the temporary file on exit. Lake runs
the Lean default kernel alongside `con-ron`.

On Linux, Lake Comparator relies on `bubblewrap` and unprivileged user
namespaces. On macOS, because Lake's built-in sandbox requires Linux
namespaces, [scripts/compare.sh](../scripts/compare.sh) wraps the entire
process tree in `sandbox-exec` with an isolated temporary `HOME`, disabled
network access, and file writes restricted to `.lake/`. It passes
`--inadvisably-no-sandbox` to Lake, which triggers the warning at the top of
[verified.txt](verified.txt). Because the macOS run does not reproduce the
hosted Linux sandbox, these local scripts should only be run on trusted
source checkouts.

### One clean build and declaration audit

[scripts/verify.sh](../scripts/verify.sh) sets `JOBS=${VERIFY_JOBS:-2}`,
with each worker running `LEAN_NUM_THREADS=1` and `lean -j1`. The
[driver](../scripts/check.py) strips the project's `.lake/build/lib/lean`
from `LEAN_PATH`, begins from an empty temporary output directory, and
[schedules](../scripts/check.py#L306) each of the 589 buildable modules once
(the longest import chain has 245 modules, which bounds achievable
parallelism). Each job writes to its own log file; the driver validates
completed logs in a fixed topological order and aborts on any build error or
unexpected warning. The timed verification below ran once with two workers.

The [source audit](../scripts/check.py#L117) checks the license text,
toolchain and dependency pins, dependency git checkouts, publication
metadata, file-size and line-count limits, `module` headers, prohibited
tokens, and reachability of every proof module. It also verifies byte-for-byte
agreement between the core plane model in `Challenge.lean` and
`Toth/Model.lean`, and [re-elaborates the specification](../scripts/check.py#L363)
(with the four `sorry` placeholders removed) in a fresh namespace. The
resulting 9 restatements cover all four comparison targets together with
almost-sure return at every vertex, finiteness of forward orbits, and the
iterated tail limit; all 144 public axiom queries and all 9 restatements
report exactly `propext`, `Classical.choice`, and `Quot.sound`.

Using [scripts/Interface.lean](../scripts/Interface.lean#L36) as a template,
the driver [generates a target checker](../scripts/check.py#L431) in the
temporary build directory for the four theorem names and their exact
proposition types. This generated script loads `Challenge` and
`Toth.Publication` into separate Lean environments and runs a
[dependency traversal](../scripts/Interface.lean#L52) from every local
declaration, including private lemmas and compiler-generated constants. It
checks the 57 challenge model declarations separately from the four statement
placeholders, and confirms that no logical declaration in the proof depends
on the executable implementations generated for 22 recursive definitions and
2 enumeration types. This preflight operates on local environments;
independent replay of exported declarations is performed separately by Lake
Comparator.

## Observed results

The measurements below were recorded for this standalone repository on
2026-12-22 UTC. Subsequent edits were confined to documentation, publication
metadata, and the offline manifest check in `scripts/check.py` (`README.md`,
`CITATION.cff`, `formalization.yaml`, `scripts/check.py`, and these
verification records), leaving all 591 Lean files (`lean-sha256` and
`inherited-sha256`) byte-for-byte unchanged. The host machine ran macOS
27.2.1 on arm64 with Python 3.15.3. Elapsed times exclude dependency fetching
and cache setup. Maximum resident set size (RSS) is the peak value reported
in bytes by macOS `/usr/bin/time -l`, which reflects a single process peak
rather than the sum across concurrent workers or a Linux cgroup peak.

| Command | Elapsed seconds | Maximum RSS in bytes | Exit status |
| --- | ---: | ---: | ---: |
| `./scripts/compare.sh` | 1542.93 | 5,843,189,760 | 0 |
| `./scripts/verify.sh` | 997.92 | 4,503,257,088 | 0 |

The local audit checked 13,732 kernel declarations across 588 proof modules,
comprising 9,789 theorems and 3,144 definitions. Including external
dependencies from Mathlib and Lean core, the combined export for the four
targets contained 59,877 declarations, all accepted by `con-ron`; both
kernels accepted all four targets in a single Comparator invocation.

The project comprises 591 Lean files (87,995 physical lines total): a
589-file core (`inherited-sha256`) proving the infinite-volume plane theorem,
the standalone specification [Challenge.lean](../Challenge.lean) (whose first
156 lines / 6,963 bytes contain the core plane-model specification matching
`Toth/Model.lean` verbatim, followed by the torus cycle-size specification),
and the 511-line module [Toth/Publication.lean](../Toth/Publication.lean)
deriving the torus theorems from the plane theorem. Every Lean file begins
with `module`, and the longest is [Solution.lean](../Solution.lean) at 1,401
lines.

The [source audit](../scripts/check.py#L117) enforces Palomar's size limits:
at most 10,000 lines per Lean file, 1,000 lines and 100 KiB for
`Challenge.lean`, 1 MiB each for `LICENSE`, `lakefile.toml`, and
`comparator.json`, and 256 KiB for `formalization.yaml`. The complete release
occupies 3,569,474 bytes, well below the 500 MiB repository limit. All
internal documentation links and source line anchors were verified to resolve.

## Identifying the checked files

```text
Repository: 606 files, 3569474 bytes
Lean files: 591
Verification inputs: 604
inherited-sha256   30d0a2340df7651638738dbb81555cf9308db1af80f71bcb602b6765cfdb41a1
lean-sha256        ff484e0286a0c927cff6af5775ae5de8ef8179f845993fed860d234ff531970e
inputs-sha256      94e7f2e8d6039c18c2712b9bf534aff98500ab546cb149158fd720e7d20093fb
repository-sha256  2b8c1c28fff337e13be3bee6517c62aaa09c29b25b916d166541cbe79764f816
```

The [manifest routine](../scripts/check.py#L230) sorts relative paths in
ascending order using forward slashes; each UTF-8 row consists of the
lowercase SHA-256 digest of the file bytes, two spaces, the relative path,
and a single LF newline, and the reported digest is the SHA-256 of the
concatenated rows.

* `inherited-sha256` covers the 589 core Lean source files (all Lean files
  other than `Challenge.lean` and `Toth/Publication.lean`).
* `lean-sha256` covers all 591 Lean source files.
* `inputs-sha256` adds the 13 non-Lean verification inputs (scripts,
  metadata, `README.md`, workflow, and version pins). The driver checks this
  digest before and after the clean build and saves `sources.sha256`
  alongside the logs in `.lake/verify-*/`.
* `repository-sha256` covers every regular file outside `.git` and `.lake`,
  including this document and [verified.txt](verified.txt). To avoid a
  circular hash, the 64 hexadecimal digits on the `repository-sha256` line in
  each of those two records are replaced by 64 zeros during this calculation
  only; the reported byte count uses the actual file sizes.

The initial commit also carries a `Source-Manifest-SHA256` trailer recording
the raw byte-for-byte digest of all release files (including both reports
without zero-substitution). On a clean checkout, the commands below print the
recorded trailer and recompute it:

```sh
git log --max-parents=0 --format='%(trailers:key=Source-Manifest-SHA256,valueonly)'
python3 -B - <<'PY'
import sys
sys.path.insert(0, "scripts")
import check
print(check.digest(check.manifest(check.release_files())))
PY
```

## Metadata and preflight

[formalization.yaml](../formalization.yaml) is written in the JSON subset of
YAML, and the
[manual GitHub Actions workflow](../.github/workflows/palomar-preflight.yml)
pins `PalomarRegistry/PalomarSubmission` at
`caa497978142027688f3644be6a876fc0a797180`. Local checks using that pinned pipeline passed `load_formalization_metadata`
(person records, ORCID checksum, original-proof provenance, and subject
codes), `inspect_lean_sources` (zero issues across all 591 files), and
`load_comparator_config` (all four target names). [CITATION.cff](../CITATION.cff)
also passed the CFF 1.2.0 schema check.

In `formalization.yaml`, Palomar's v0.4 person records are used for the
project author and original-proof source, while background papers use string
author lists. Because the upstream `v0.4.schema.json` expects strings in all
author lists, flattening those two person records to names validates against
the upstream schema while the committed file retains Palomar's person
objects. Since the upstream schema leaves `alignment` free-form,
`scripts/check.py` explicitly verifies `alignment.targets` against the four
targets in `comparator.json`.

All results reported above were obtained locally; hosted CI verification,
Palomar Registry acceptance, and independent peer review are outside the
scope of this record.
