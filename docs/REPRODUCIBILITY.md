# Reproducing adjacent strict interlacing

The [verification package](../verification/) supports three checks. The inventory reads files and compares hashes. Two Python programs verify the numerical certificates in the proof. A separate Lean build proves the theorem for every positive integer. Lean reads its own data from the source modules and has no dependency on a Python verdict.

## Check the files

Start in the repository root. The commands below use Bash on Linux, GNU coreutils and Python 3.12.3 with its standard library. Keep the package tree unchanged and place output elsewhere.

```bash
set -eu
cd verification
sha256sum --quiet -c SHA256SUMS
python3 -IB check.py
```

The script checks the file inventory, reconstructs the imports reachable from `Final`, compares module source digests with the [build index](../verification/V/closure.json), checks the two recorded axiom lists, and counts the interval endpoints and witness records. It also checks the ordering of all intervals within and across rows. A successful inventory leaves the endpoint signs, witness inequalities and proof terms for the checks below.

## Verify the certificates

Run from `verification/`. Leave assertions enabled. Both entry points reject optimized Python.

```bash
python3 -B certificates/finite.py
python3 -B certificates/exact.py
```

* **Finite rows.** Expect 263,682 endpoint signs for rows 1 through 513 and 512 adjacent pairs. Each line of `rational_intervals.txt` gives the degree followed by successive left and right integer endpoints. For $Q=2^{52}$, the map $p\mapsto(p-Q)/(p+Q)$ takes $(-Q,Q)$ increasingly onto the negative real axis. The checker forms the original binomial weights and evaluates their polynomial at $1+X$. It takes the Turán differences and removes a positive common factor. Its integer Horner filter uses the reciprocal polynomial when needed to keep the argument in $[-1,0)$, so its absolute value is at most one. The accumulated rounding error is at most the degree. Inconclusive signs trigger exact homogeneous evaluation. Use `finite.py` to enforce the input hashes and the full range. The file `finite-source.txt` is a payload for this wrapper. Running that file directly with optimization would skip mathematical assertions.
* **Moment bounds.** Expect 12 lines of bounds followed by `verified integer cells 15520`. The 388 surviving parameter strips each have 40 angle intervals. Each line of `witness.txt` holds nine integers for one cell. The checker encloses the trigonometric grid, calculates rational bounds, and checks the six coefficients of the differential inequality in two ways. It also verifies each strip average including the margin of $1/1000$. For the twelve peak values printed in units of $10^{-12}$, [the exact comparison with Table 1](TABLE.txt) gives the six-place upper bounds. For each printed integer $v$, compute `(v + 999999) // 1000000` and divide by one million. The floating-point candidate search in `pilot.py` is unused during verification.

## Prepare Lean and its libraries

The recorded platform is **Linux AArch64**. The builder requires the exact version string in [environment.json](../verification/environment.json), including architecture and Lean commit. The file pins all nine Git checkouts. Mathlib's own `lake-manifest.json` pins the other eight. The loader uses the eight build directories in [paths.json](../verification/S/paths.json). `Cli` is checked at its pinned commit and needs no separate load path.

For a new environment with Git, elan and network access, run the following from `verification/`. The temporary directory must have room for Mathlib, its dependencies and the local build. To use a prepared installation, set `tool`, `pkgs` and `work` to absolute paths and skip the download block. Each package must be accessible directly under `pkgs` by its key in `environment.json`.

```bash
set -eu
work=$(mktemp -d)
pkgs="$work/packages"
mkdir "$pkgs"
elan toolchain install leanprover/lean4:v4.33.1
git clone --filter=blob:none --no-checkout \
  https://github.com/leanprover-community/mathlib4.git "$pkgs/mathlib"
git -C "$pkgs/mathlib" checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
tool=$(cd "$pkgs/mathlib" && lean --print-prefix)
(cd "$pkgs/mathlib" && "$tool/bin/lake" exe cache get)
for name in Cli LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets
do
  ln -s "$pkgs/mathlib/.lake/packages/$name" "$pkgs/$name"
done
```

Keep the locked manifest when preparing the libraries. If the corresponding cache is unavailable, use `lake build Mathlib` in that Mathlib checkout with the same toolchain. The build trusts the compiler and external library objects. The environment check verifies version, Git HEADs, the Lake lock and direct Mathlib object paths. It cannot authenticate an existing cache or detect every local modification to an external dependency.

## Rebuild and replay

Continue in `verification/`. The last argument must be a new directory. The driver checks the frozen source list, compiles all 390 local modules in dependency order into an empty object tree and runs `leanchecker --verbose` on each module. It writes separate logs to the new output directory. The recorded builds used up to 10,354,448 KiB for a single command. Allow several hours for a serial run.

```bash
python3 -IB check.py "$tool" "$pkgs"
python3 -IBu rebuild.py "$tool" "$pkgs" "$work/replay"
cat "$work/replay/Final.lean.log" "$work/replay/Final.kernel.log"
```

Expect the last module to be `390 Final`, followed by its object digest. Both declarations in [Final.lean](../verification/S/Final.lean) must report exactly `propext`, `Classical.choice` and `Quot.sound`. The final kernel log must read `replaying Final`. Success requires a zero exit status from the driver. Object digests in the index describe the recorded build. The driver checks the new proof terms by kernel replay.

## Match the theorem to the proof

| Claim | Lean source and interpretation |
| --- | --- |
| Coefficients and quantifiers | [Boros.lean](../verification/S/Boros.lean) defines the binomial sum divided by $4^n$, the two boundary conventions and `Problem`. For every $n\ge1$, `Rows` lists all real zeros in strictly increasing order and requires negativity. `Pair` places zero-based entry $i$ strictly between entries $i$ and $i+1$ of the next row. |
| Multiplicity | [Brackets.lean](../verification/S/Brackets.lean) identifies polynomial evaluation with the row function. [SimpleBM.lean](../verification/S/SimpleBM.lean) uses the degree bound and the count of distinct roots to prove exact degree and multiplicity one. `original_coefficients_and_roots` states both conclusions for both rows. |
| Last finite pair | [FiniteBM.lean](../verification/S/FiniteBM.lean) relates integer signs to the original polynomial. [Pair512.lean](../verification/S/Pair512.lean) uses rows 512 and 513. [Join512.lean](../verification/S/Join512.lean) gives every pair with lower degree from 1 to 512. |
| Induction | [CombineMoments.lean](../verification/S/CombineMoments.lean) supplies the moment estimates. The step in [Angular.lean](../verification/S/Angular.lean) applies for $n\ge513$ given `Rows n`. The induction in `BorosMoll.assemble` uses the second row of the preceding pair, starting with row 513, to obtain the next pair. `adjacent_strict` discharges the finite premise. |

## Recorded build

The [summary](../verification/V/summary.json) identifies the [source manifest](../verification/S/SHA256SUMS) by SHA-256 `bfe05fd4b499c99687cc62771a97c4a4b3ee6bd21041d75958497c9b0572cd93`. The index records 324 finite and shared modules built under an [earlier manifest](../verification/V/finite-source.sha256). Their complete local import closure has identical source bytes in the final tree. Another 65 analytic modules and `Final` were built under the final manifest. All 390 modules underwent kernel replay. The compiler issued 26 warnings about unused or redundant tactics. Only hashes of the original objects, logs and per-module receipts are distributed with this index. The replay above produces fresh evidence from the single final tree.

The [build scope](build-scope.json) distinguishes the historical builds from the fresh replay. The [release record](../evidence/run.json) binds these checks to the source revision. The historical kernel logs include a timing line after the replay message. The [kernel index](../evidence/kernel.tsv) gives the replay message and a digest of the entire original log. The [build index](../evidence/build.tsv) gives the manifest, compiler log digest and elapsed time from each module receipt. For this edition, the final module was compiled and replayed again using those verified imports. Its object digest matched the index. A new build with the driver above omits the historical timing line.
