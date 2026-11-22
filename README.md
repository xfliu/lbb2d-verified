# lbb2d-verified

Code, certificates and data for the paper

> Xuefeng Liu, *Verified two-sided bounds for the inf-sup constant of the divergence on planar polygons* (2026), arXiv preprint.

The repository lets a reader re-check every certified number of the paper. Quick check (Python >= 3.8, standard library only):

```
sha256sum -c SHA256SUMS                 # integrity of all files
python3 validation/check_manifest.py    # re-derive the 272 numbers listed in MANIFEST.csv (expected: 251 OK, 0 FAIL)
python3 validation/check_rounding.py    # exact-arithmetic check of the decimal roundings (expected: 61 checks, 0 failures)
```

Re-running the verifier itself needs python-flint 0.9.0 (see Section 4 below and `verifier/`). Corrector dumps and Lean exports
(63 files, 28.5 GB) are too large for GitHub; they are listed with their sha256 in `LARGE_FILES.csv` and are available from the author.

License: code under the MIT License (`LICENSE`); certificates, logs and data under CC BY 4.0.

---

# Supplementary archive: verified two-sided bounds for the inf-sup constant on polygons (2D)

This archive contains what a referee needs to re-check every certified number of the paper: the verifier source at the exact
revisions used, the design data, the logs of every certifying run, the trial functions of the enclosed upper bounds for β,
the Lean 4 sources, and the code and data of the Stokes application. `MANIFEST.csv` maps each number in the tables, the abstract and the
numerical text to the run that produced it.

Contents at a glance:

| path | contents |
|---|---|
| `MANIFEST.csv` | 272 rows, one per number printed in the paper (tables tab:square, tab:other, tab:rect, tab:summary, tab:app-square, tab:app-all; abstract; numerical text). Columns: run id, data file + sha256, verifier + sha256, rerun command, log, certificate JSON, corrector sha256 / file, host, Lean status, wall time, memory |
| `SHA256SUMS` | sha256 of every file in this archive (`sha256sum -c SHA256SUMS`) |
| `LARGE_FILES.csv` | 63 files (28.5 GB) that are **not** in the archive: corrector dumps and Lean exports/proposals, with size, sha256 (computed on the servers) and location |
| `verifier/` | `lbb_polygon_certify.py` (revision 4, sha256 `f8846e0e…`, used for all matrix-weight certificates), the export variant used for Lean (`cbe4b5af…`), data builder, pipeline module, independent Gram-quadrature check, older revisions 1–3.1 (scalar weight, paper §summary) and round-1 square scripts, environment recipes |
| `data/` | the 27 design-data files (`.npz`) referenced by any certificate (polygon, mesh, multiplier nodal values, passive/active labels, cells, Taylor centres and radii); each sha256 equals the one recorded in the certificate and printed in the log |
| `certificates/` | one folder per verifier run `R<round>/<run>/`: verifier log, stdout, `/usr/bin/time` output (round 5), the original job script, and `certificate.json` (original command, rerun command, parsed per-κ0 corrector sha256 / Λ_up+ε / RESULT line, the certified entries). Also `certified_results.json` (rounds 1–4), `lbb2d_rect_family.json` (round 5), `negative_controls/` (κ0 just below the certified value, corrupted correctors), `gram_checks/` (independent adaptive quadrature of sampled Gram entries), `scans/` (floating-point predictions only) |
| `trial/` | trial-function certifier `lbb2d_certify_lower.py` (final version `4fdb93bf…`) and the two earlier versions that produced the round-2/3 certificates, every trial function used in the paper (`trial_*.json`, exact dyadic coefficients) with its Arb certificate (`cert_*.json/.log`), `make_trial_bounds.py` + `lbb2d_runs.csv` → `trial_bounds.json` |
| `lean/` | Lean 4 sources (`lbbcheck_sources_v2.tar.gz`, `lbbfull_src.tar.gz`, `lbbreliab_src.tgz`), small-file snapshots of the three Lake projects (sources, run scripts, logs; no `.lake`), build/axiom logs, `VALIDATION_REPORT.md`, and the exact exports of the two square certificates (`exports/*.txt.gz`) |
| `stokes/` | Julia code (`StokesApost.jl`, `problems.jl`, `run_case.jl`, `crosscheck.jl`, `vfem_lambda1.jl`), the run scripts (`phase*.sh`), all run results (CSV, logs, meshes) in `results/p1..p3`, `make_tables.py`, the generated `tables.tex`, the VFEM.jl `Project.toml`/`Manifest.toml` |
| `validation/` | `check_manifest.py`, `check_rounding.py` (standard-library Python, exact arithmetic), `run_validation.sh` + `compare_reruns.py`, and in `validation/out/` the results of running them for this release |

## 1. Software

| component | version |
|---|---|
| verifier environment, rounds 1–4 (server A) | Python 3.11.18 (conda-forge), numpy 2.4.6, scipy 1.17.1, python-flint 0.9.0 (PyPI wheel, bundles FLINT 3.6.0 incl. Arb), reference BLAS 3.9.0 interface; recipe `verifier/environment/mkenv_serverA.sh` |
| verifier environment, round 5 (server B) | Python 3.11.18, numpy 2.4.6, scipy 1.17.1, python-flint 0.9.0 (conda-forge, FLINT 3.5.0); cvxpy/Clarabel installed but not used by the verifier; recipe `verifier/environment/mkenv_serverB.sh` |
| Lean | toolchain `leanprover/lean4:v4.35.0-rc3`; Mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e` (tag `v4.35.0-rc3`); other packages pinned in `lean/*_project_snapshot/lake-manifest.json` |
| Julia (Stokes) | Julia 1.12.6; IntervalArithmetic.jl 1.0.8 (Manifest git-tree-sha1 `3e6273749a2df3a5c9067657510ad01ba5039a92`); VFEM.jl 0.1.0-dev (author's library, not a git checkout on the server; `stokes/VFEM_environment/` holds its Project/Manifest; sha256 over the sorted sha256 list of its 75 `src/**/*.jl` files: `cb4517bef68dd9b648a0071f19d431c18b65a154d6d0bbe6214f1055010c03ba`). VFEM.jl itself is not included |

The proof path uses only exact integers/rationals (Python `int`, `fractions`, FLINT `fmpz_mat`) and Arb ball arithmetic at 384 bits.
numpy/scipy are used only as an oracle (correctors, scalings, approximate factor F, approximate eigenbasis V) whose output enters the proof as exact dyadic numbers.

Hosts: "server A" is a 96-core / 251 GB shared-memory machine (rounds 1–4, Lean, Stokes); "server B" is a 224-core / 3 TB machine (round 5: rectangle family and the 512-sector square). Neither has a job scheduler.

## 2. Verification path

All commands are run from the root of this archive.

1. **Integrity** (seconds): `sha256sum -c SHA256SUMS`
2. **Paper ↔ files** (seconds, standard-library Python ≥ 3.8): `python3 validation/check_manifest.py`.
   For each MANIFEST row it reads the value from the source file and compares it with the printed value. Checks: certified κ0 = the rational in `certificate.json` *and* in the `RESULT: CERTIFIED` line of the log; β ≥ ⌊10⁶√((1−κ0)/2)⌋/10⁶ in integer arithmetic; margin = 1 − Λ_up+ε from the log; fan floor κ_P, N and corrector-node counts from the log/certificate; trial bounds from the Arb certificate; √(1/2−1/π) and 2/π with a rigorous rational enclosure of π; the Stokes cells against `stokes/reference_outputs/tables.tex`; λ₁ and C_F from the VFEM logs.
   Result for this release: **272 rows, 251 checked OK, 0 failed, 21 without an automatic rule** (statuses INFO, ANALYTIC_LITERATURE, FLOAT_*, MISSING, DISCREPANCY; see §6).
3. **All 53 certified statements** (rounds 1–5, including those not printed in the paper): `python3 validation/check_rounding.py` re-derives every decimal β bound and checks that the log certifies the κ0 (61 checks, 0 failures).
4. **Trial bounds** (seconds to a minute each): `python trial/lbb2d_certify_lower.py certify --trial <trial_*.json> --out out.json`. The MANIFEST `command` column gives the command for each trial row. The certifier re-encloses I₁, I₂ and 𝒩 with the Arb integrator from the stored exact coefficients and prints `CERTIFIED kappa >= …`.
5. **Certificates** ("one command per table row", see §3): the MANIFEST column `command` re-runs the verifier with the original arguments, procs and thread settings. Expected result: the same `RESULT: CERTIFIED` line, the same Λ_up+ε and the same corrector sha256 as in the stored log. The columns `wall_s`/`peak_GB` give the original per-κ0 wall time and the peak memory of the whole process (sum of proportional set sizes). Several original commands list more than one κ0, some of which were deliberately not certifiable (negative controls); to re-check one row only, keep only that κ0 in `--kappa0`. The correctors are computed per κ0, and the rerun in `validation/out/verifier/` confirms that a single-κ0 rerun reproduces the stored corrector hash.
6. **Lean**: see `lean/VALIDATION_REPORT.md`. Level A (`Lbbcheck/LevelA.lean`, kernel-only) is the κ0 → β step for the 37 statements of rounds 1–4. Level B (checker v2, soundness kernel-checked, evaluation by `native_decide`) checks the exported last stage of five certificates: sqf_n64 15919/25000, sqf_n256 3979/6250, rectangle 3501/5000, L-shape 1019/1250, square with hole 4761/5000. The exports of the two square certificates are in `lean/exports/`; the other three exports (0.9–1.9 GB) and all proposals are listed in `LARGE_FILES.csv`. Build commands are in `lean/*_project_snapshot/*.sh`, and timings in `lean/VALIDATION_REPORT.md` (43 s / 7 GB per square certificate; 25–43 min and 11–17 GB for the others).
7. **Stokes**: `julia --project=<VFEM.jl> -t 8 stokes/code/run_case.jl <domain> 4,8,16,32,64,128 3 1,4 [λ₁-lower]` (exact lines in `stokes/code/phase2.sh`), then `python stokes/code/make_tables.py stokes/results` regenerates `tables.tex`. For this release the regenerated file is byte-identical to `stokes/reference_outputs/tables.tex`, and all 76 cells of tab:app-square / tab:app-all equal the paper. The finest 2D meshes take 3–13 min and up to 15 GB. λ₁ lower bounds: `julia --project=<VFEM.jl> stokes/code/vfem_lambda1.jl lshape|hole 16|32` (30 s at h=1/16, 5 min at h=1/32).

`bash validation/run_validation.sh` (with `PY=<python with python-flint 0.9.0>`, optionally `JULIA=… VFEM=…`) runs steps 1–4, two verifier reruns (about 4 min each), all trial reruns, the rebuild of the data files, and a small Stokes rerun. It writes `validation/out/SUMMARY.txt`. For this release it was run on server A with the server-A environment: **55 OK, 0 FAIL**.
- Two verifier reruns (sqf_n64 15919/25000: 324 s, 3.1 GB; sq3_r02 319/500: 239 s, 5.0 GB) reproduce the corrector sha256, Λ_up+ε and RESULT line of the original logs.
- All 13 trial certificates used in the paper reproduce their exact κ_low.
- All 22 data files with recorded options are rebuilt bit for bit (§5).
- The Stokes square run at s = 4, 8, 16 and λ₁ for the L-shape at h = 1/8 reproduce the stored values exactly.
The long certificates (10 min to 2 h each) were **not** re-run for this release; their evidence is the stored logs.

## 3. One command per table row

The value is the certified κ0 printed in the table; β ≥ and the margin of the same row come from the same run. Wall time is per κ0 as recorded in the certificate entry; peak memory is that of the whole run.

| table / row | value | run id | wall / peak | command (from the supplement root) |
|---|---|---|---|---|
| tab:square n=16 / 12353 | 0.638 | `R4.cert_mw_sq3_n1` | 236 s / 7.6 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sq3_r02.npz --weight matrix --kappa0 6377/10000,319/500 --nref 1 --procs 4 --log rerun_cert_mw_sq3_n1.log --dump rerun_dump_mw_sq3_n1.npz` |
| tab:square n=16 / 49793 | 0.63775 | `R4.cert_mw_sq3_n2b` | 852 s / 6.0 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sq3_r02.npz --weight matrix --kappa0 2551/4000 --nref 2 --procs 4 --log rerun_cert_mw_sq3_n2b.log --dump rerun_dump_mw_sq3_n2b.npz` |
| tab:square n=64 | 0.63676 | `R4.cert_mw_sqf64_n1` | 211 s / 3.7 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqf_n64.npz --weight matrix --kappa0 2547/4000,15919/25000,31839/50000,398/625 --nref 1 --procs 4 --log rerun_cert_mw_sqf64_n1.log --dump rerun_dump_mw_sqf64_n1.npz` |
| tab:square n=128 / 49121 | 0.63671 | `R4.cert_mw_sqf128_n1` | 392 s / 4.9 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqf_n128.npz --weight matrix --kappa0 6367/10000,63671/100000,15918/25000,63673/100000 --nref 1 --procs 4 --log rerun_cert_mw_sqf128_n1.log --dump rerun_dump_mw_sqf128_n1.npz` |
| tab:square n=128 / 196673 | 0.63665 | `R4.cert_mw_sqf128_n2` | 926 s / 11.8 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqf_n128.npz --weight matrix --kappa0 15916/25000,12733/20000 --nref 2 --procs 4 --log rerun_cert_mw_sqf128_n2.log --dump rerun_dump_mw_sqf128_n2.npz` |
| tab:square n=256 | 0.63664 | `R4.cert_mw_sqf256_n2b` | 2892 s / 19.9 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqf_n256.npz --weight matrix --kappa0 3979/6250 --nref 2 --procs 4 --log rerun_cert_mw_sqf256_n2b.log --dump rerun_dump_mw_sqf256_n2b.npz` |
| tab:square n=512 | 0.63663 | `R5.cert_sqf_n512_nref2` | 7520 s / 40.0 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/sqf_n512.npz --kappa0 63663/100000 --nref 2 --procs 6 --log rerun_cert_sqf_n512_nref2.log --dump rerun_dump_sqf_n512_nref2.npz` |
| tab:other rectangle nref1 | 0.7004 | `R4.cert_mw_rect_n1` | 618 s / 18.4 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/rect_r002.npz --weight matrix --kappa0 3501/5000,1751/2500 --nref 1 --procs 6 --log rerun_cert_mw_rect_n1.log --dump rerun_dump_mw_rect_n1.npz` |
| tab:other rectangle nref2 | 0.7002 | `R4.cert_mw_rect_n2` | 1788 s / 20.8 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/rect_r002.npz --weight matrix --kappa0 7001/10000,3501/5000 --nref 2 --procs 6 --log rerun_cert_mw_rect_n2.log --dump rerun_dump_mw_rect_n2.npz` |
| tab:other rectangle * (centred copy, nref3) | 0.70012 | `R5.cert_rectc_r1_2_t16_nref3` | 5034 s / 36.9 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rectc_r1_2_t16.npz --kappa0 17503/25000 --nref 3 --procs 5 --log rerun_cert_rectc_r1_2_t16_nref3.log` |
| tab:other L-shape nref1 | 0.8153 | `R4.cert_mw_lsh_n1` | 2582 s / 25.6 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/lsh_r002.npz --weight matrix --kappa0 1019/1250,8153/10000 --nref 1 --procs 4 --log rerun_cert_mw_lsh_n1.log --dump rerun_dump_mw_lsh_n1.npz` |
| tab:other L-shape nref2 | 0.8152 | `R4.cert_mw_lsh_n2` | 6151 s / 22.9 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/lsh_r002.npz --weight matrix --kappa0 1019/1250 --nref 2 --procs 4 --log rerun_cert_mw_lsh_n2.log --dump rerun_dump_mw_lsh_n2.npz` |
| tab:other square with hole nref1 | 0.9524 | `R4.cert_mw_sqh3_n1` | 1489 s / 19.6 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqh3_r08.npz --weight matrix --kappa0 4761/5000,2381/2500 --nref 1 --procs 4 --log rerun_cert_mw_sqh3_n1.log --dump rerun_dump_mw_sqh3_n1.npz` |
| tab:other square with hole nref2 | 0.9522 | `R4.cert_mw_sqh3_n2b` | 3784 s / 17.1 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/lbb_polygon_certify.py --data data/sqh3_r08.npz --weight matrix --kappa0 4761/5000 --nref 2 --procs 4 --log rerun_cert_mw_sqh3_n2b.log` |
| tab:rect r=1/4 | 0.9047 | `R5.cert_rect_r1_4_t16_nref2` | 4515 s / 15.1 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rect_r1_4_t16.npz --kappa0 9047/10000 --nref 2 --procs 5 --log rerun_cert_rect_r1_4_t16_nref2.log` |
| tab:rect r=3/8 | 0.805 | `R5.cert_rect_r3_8_t16_nref2` | 3460 s / 16.6 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rect_r3_8_t16.npz --kappa0 161/200 --nref 2 --procs 5 --log rerun_cert_rect_r3_8_t16_nref2.log` |
| tab:rect r=1/2 | 0.70012 | `R5.cert_rectc_r1_2_t16_nref3` | 5034 s / 36.9 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rectc_r1_2_t16.npz --kappa0 17503/25000 --nref 3 --procs 5 --log rerun_cert_rectc_r1_2_t16_nref3.log` |
| tab:rect r=9/16 | 0.6581 | `R5.cert_rectc_r9_16_t16_nref3` | 5034 s / 36.3 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rectc_r9_16_t16.npz --kappa0 6581/10000 --nref 3 --procs 5 --log rerun_cert_rectc_r9_16_t16_nref3.log` |
| tab:rect r=5/8 | 0.6382 | `R5.cert_rect_r5_8_t64_nref2` | 5587 s / 36.0 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rect_r5_8_t64.npz --kappa0 3191/5000 --nref 2 --procs 5 --log rerun_cert_rect_r5_8_t64_nref2.log` |
| tab:rect r=3/4 | 0.63664 | `R5.cert_rect_r3_4_n512_nref2` | 4482 s / 42.0 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rect_r3_4_n512.npz --kappa0 3979/6250 --nref 2 --procs 6 --log rerun_cert_rect_r3_4_n512_nref2.log` |
| tab:rect r=7/8 | 0.636635 | `R5.cert_rect_r7_8_n512_nref2` | 4817 s / 43.1 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/rect_r7_8_n512.npz --kappa0 127327/200000 --nref 2 --procs 6 --log rerun_cert_rect_r7_8_n512_nref2.log` |
| tab:rect r=1 | 0.63663 | `R5.cert_sqf_n512_nref2` | 7520 s / 40.0 GB | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python verifier/lbb_polygon_certify.py --weight matrix --data data/sqf_n512.npz --kappa0 63663/100000 --nref 2 --procs 6 --log rerun_cert_sqf_n512_nref2.log --dump rerun_dump_sqf_n512_nref2.npz` |
| Sec. summary, scalar weight (text) square (n=16, two rings) | 0.63772 | `R2.v2_sq_n3_063772` | 2258 s / 50.4 GB | `OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8 python verifier/revisions/lbb_polygon_certify_rev2.py --data data/sq_r08_p16.npz --kappa0 15943/25000 --nref 3 --procs 32 --log rerun_v2_sq_n3_063772.log --dump rerun_dump_v2_sq_n3.npz` |
| Sec. summary, scalar weight (text) rectangle | 0.7008 | `R2.v2_rect_n2` | 726 s / 11.0 GB | `OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8 python verifier/revisions/lbb_polygon_certify_rev2.py --data data/rect_r002.npz --kappa0 7008/10000 --nref 2 --procs 10 --log rerun_v2_rect_n2.log --dump rerun_dump_v2_rect_n2.npz` |
| Sec. summary, scalar weight (text) L-shape | 0.8154 | `R2.v2_lsh` | 1119 s / 16.1 GB | `OPENBLAS_NUM_THREADS=8 OMP_NUM_THREADS=8 MKL_NUM_THREADS=8 python verifier/revisions/lbb_polygon_certify_rev2.py --data data/lsh_r002.npz --kappa0 4077/5000 --nref 1 --procs 14 --log rerun_v2_lsh.log --dump rerun_dump_v2_lsh.npz` |
| Sec. summary, scalar weight (text) square with hole | 0.955 | `R3.cert_sqh_a_n1` | 4759 s / 45.0 GB | `OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 LBB_THREADS=2 python verifier/revisions/lbb_polygon_certify_rev3_0.py --data data/sqh_a.npz --kappa0 191/200 --nref 1 --procs 12 --log rerun_cert_sqh_a_n1.log --dump rerun_dump_sqh_a_n1.npz` |

Trial (upper-bound-for-β) rows:

| table / row | value | run id | wall / peak | command (from the supplement root) |
|---|---|---|---|---|
| tab:rect r=1/4 | 0.904564387222 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/rect_family/p1/trial_rect_r1_4_C_deg40_m40.json --out rerun_cert_rect_r1_4_C_deg40_m40.json` |
| tab:rect r=3/8 | 0.804867674457 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/rect_family/p1/trial_rect_r3_8_A_deg32_m20.json --out rerun_cert_rect_r3_8_A_deg32_m20.json` |
| tab:rect r=1/2 | 0.700056156290 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/rect_family/p1/trial_rect_r1_2_A_deg32_m20.json --out rerun_cert_rect_r1_2_A_deg32_m20.json` |
| tab:rect r=9/16 | 0.657887461604 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/rect_family/p1/trial_rect_r9_16_C_deg40_m40.json --out rerun_cert_rect_r9_16_C_deg40_m40.json` |
| tab:rect r=5/8 | 0.636712977439 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/rect_family/p3/trial_rect_r5_8_G_deg32_m80.json --out rerun_cert_rect_r5_8_G_deg32_m80.json` |
| tab:summary rectangle (0,2)x(0,1) | 0.700056156290 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round2/trial_rect2x1_m20_deg32.json --out rerun_cert_rect2x1_m20_deg32.json` |
| tab:summary L-shape | 0.815074344196 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round2/trial_lshape_m20_deg32.json --out rerun_cert_lshape_m20_deg32.json` |
| tab:summary square with hole | 0.952086244272 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round3_square_hole/trial_squarehole_d32_L32_m40_n14.json --out rerun_cert_squarehole_d32_L32_m40_n14.json` |
| Sec. rect/L/hole (text) rectangle | 0.700056156290 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round2/trial_rect2x1_m20_deg32.json --out rerun_cert_rect2x1_m20_deg32.json` |
| Sec. rect/L/hole (text) L-shape | 0.815074344196 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round2/trial_lshape_m20_deg32.json --out rerun_cert_lshape_m20_deg32.json` |
| Sec. rect/L/hole (text) square with hole (176 coeff.) | 0.952086244272 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round3_square_hole/trial_squarehole_d32_L32_m40_n14.json --out rerun_cert_squarehole_d32_L32_m40_n14.json` |
| Sec. rect/L/hole (text) square with hole (36 coeff.) | 0.951895821127 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round3_square_hole/trial_squarehole_d6_L6_m20_n3.json --out rerun_cert_squarehole_d6_L6_m20_n3.json` |
| Sec. summary, other polygons (text) equilateral triangle | 0.826974445484 | `` |  | `python trial/lbb2d_certify_lower.py certify --trial trial/round2/trial_triangle_m80_deg16.json --out rerun_cert_triangle_m80_deg16.json` |

Rows of Table tab:summary and of the abstract reuse the runs above (see MANIFEST). The β upper bounds for the square and for r ≥ 3/4 are √(1/2 − 1/π) rounded up (Lemma kess, essential spectrum; a literature result, not a computation).

## 4. Correctors

The correctors χ_j are **proposals**. The verifier computes them itself with a floating-point oracle (scipy sparse direct solve) and rounds them to integer arrays `Xr`, `Xi` with dyadic scalings `2^-sx`. From then on they are exact data. Every inequality of the certificate is then checked for *these* correctors in exact/ball arithmetic. Any corrector gives a valid certificate if the check passes; a poor corrector only makes the check fail. The correctors therefore do not have to be trusted, only identified. Each log prints the sha256 of the integer corrector arrays (`[C] correctors … sha256 = …`, column `corrector_sha256` of the MANIFEST). A rerun with the same data, procs and BLAS/OMP thread settings reproduces that hash (checked for two certificates in `validation/out/`, and for all five Lean-exported certificates in `lean/VALIDATION_REPORT.md`). With different thread settings or library builds the float oracle may return slightly different correctors. The hash then differs, but the verdict is decided by the exact check and is expected to be the same: all margins are at least 1.5·10⁻⁵.

The corrector arrays are large (0.1–3.3 GB per run as `.npz`), so they are **not** in this archive. `LARGE_FILES.csv` lists every saved corrector dump (`dump_*.npz`, written by `--dump`, containing `Xr`, `Xi`, `sx`, `e_sc` and float copies of R_mid etc. for the **last** κ0 of the run) with size, sha256 and location; they are available from the authors on request. To regenerate the correctors of any row, run its MANIFEST command with `--dump <file>.npz` and only that row's κ0 in `--kappa0`. For several rows no dump was saved (e.g. the hole certificate 4761/5000 and all round-5 runs except the 512-sector square), and some dumps belong to another κ0 of the same run. The MANIFEST column `corrector_file` says which case applies. The Lean exports (`lbbx_*.txt`) do not contain the correctors (only the last-stage matrices); see paper §implementation (iii).

Locations in `LARGE_FILES.csv` are given relative to project directories on the two servers (`server-A:lbbcert/…`, `server-A:lean-projects/…`, `server-B:lbbrect/…`).

## 5. Data and builders

The design data in `data/` are inputs of the proof. The verifier checks all their properties exactly (tiling, boundary, distances, disks inside the polygon, passive/active labels), so they need not be trusted either. To regenerate them, run `PYTHONPATH=verifier python verifier/lbb_polygon_build_data.py <options> --out x.npz` with the options recorded in `certificates/certified_results.json` (`round4_data_builder_options`) and in `lbb2d_rect_family.json` (`data_builder_options` per entry). The round-2 files (`sq_r08_p16`, `rect_r002`, `lsh_r002`) come from `verifier/builder_versions/lbb_polygon_build_data_round2.py` with the options in `certificates/R2/*/job_*.sh` / `validation/rebuild_jobs.txt`. For this release (see `validation/out/SUMMARY.txt`), all 22 data files with recorded options were rebuilt bit-identically on server A. The 19 round-4/5 files are reproduced by the final builder, and the five round-4 files also by the round-4 builder. The three round-2 files are reproduced only by the round-2 builder; the final builder gives different files for them.

## 6. Known gaps and deviations (read this)

- **MISSING (3 MANIFEST rows):** the floating-point diagnostics "between 8.5·10⁻³ and 1.9·10⁻² above κ_P … within 6.2·10⁻⁵" (paper §summary, scalar weight). These are not certified numbers, and the run rows behind them were not located.
- **DISCREPANCY (2 rows):** (a) the text says the square enclosure leaves an interval of length 6.3·10⁻⁶ for β. From the packaged numbers, √(1/2−1/π) − 0.426245 = 6.23·10⁻⁶, and the exact width √(1/2−1/π) − √((1−0.63663)/2) = 6.00·10⁻⁶. (b) Paper §implementation (iv) says the κ0 → β step is kernel-checked "for all certified statements". `LevelA.lean` contains only the 37 statements of rounds 1–4. The 16 round-5 statements (rectangle family, 512-sector square 63663/100000, centred rectangles 17503/25000 and 6581/10000) are checked only by `validation/check_rounding.py` (exact integer arithmetic), not in Lean.
- The 512-sector square certificate (the headline β ≥ 0.426245) is **not** Lean-checked at Level B. Neither are the round-5 certificates nor the nref-1 certificates of the other domains.
- Two intermediate data-builder versions used in round 5 (sha256 `4bb25b86…`, `4e42ba32…`) were not preserved. Only the final builder (`e69c5c31…`) is included. It reproduces all 14 round-5 data files bit for bit (validation/out).
- No builder options are recorded for `sqh_a`, `sqh_b`, `cz1`, `cz5` (round 3) and the round-1 file. These files are included verbatim; only `sqh_a` is behind a printed number (scalar weight, κ ≤ 0.955).
- Round-1 logs print β ≥ 0.412311 for κ0 = 33/50, which is rounded to nearest; √0.17 = 0.4123106. The JSON and Lean Level A carry the correctly rounded-down 0.41231. Round 1 is not used in the paper.
- The verbatim logs, job scripts and JSON files contain the original host aliases and absolute server paths. They are kept unmodified as evidence; their sha256 are in `SHA256SUMS`.
- VFEM.jl (the author's interval FEM library used for C_F and the Stokes evaluation) is referenced by version information but not included.

## 7. Status codes used in MANIFEST.csv

CERTIFIED (verifier certificate) · ENCLOSED_TRIAL (Arb-enclosed Rayleigh quotient of an explicit trial function) · STOKES_VERIFIED (interval evaluation in Julia) · ANALYTIC_LITERATURE (closed form / literature, e.g. 2/π, √(1/2−1/π), Horgan–Payne) · DERIVED (arithmetic on certified values) · NOT_CERTIFIED_CONTROL (the verifier is shown to fail) · FLOAT_NOT_CERTIFIED / FLOAT_COMPARISON (floating point, for comparison only) · INFO · MISSING · DISCREPANCY.
Counts in this release: ANALYTIC_LITERATURE 14, CERTIFIED 119, DERIVED 6, DISCREPANCY 2, ENCLOSED_TRIAL 29, FLOAT_COMPARISON 16, FLOAT_NOT_CERTIFIED 5, INFO 15, MISSING 3, NOT_CERTIFIED_CONTROL 3, STOKES_VERIFIED 60.

## Public-release redaction

For the public release, host names, the user name and absolute server paths were replaced in the job scripts, raw logs,
certificate JSON metadata and archived log files (279 files): the three compute servers are `server-A`, `server-B`, `server-C`, and
the project roots are `$SERVER_A_ROOT`, `$SERVER_B_ROOT`, `$HOME`. Tar members carry owner `user`. Python byte-code caches were removed.
No number, certificate entry, data file (`data/*.npz`), verifier or trial-function source was changed; every sha256 recorded in
`MANIFEST.csv`, in the certificates and in the logs refers to an unchanged file. The two copies of `certified_results.json` were left
byte-identical (their sha256 is recorded in the auto-generated Lean file `LevelA.lean`); they still contain the host label `ssh:hpc`.
`SHA256SUMS` was regenerated after the redaction.
