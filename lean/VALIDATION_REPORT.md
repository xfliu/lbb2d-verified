# Lean 4 / Mathlib validation of the LBB (inf-sup) certificates — version 2

Project `lbbcheck` (Lean `v4.35.0-rc3`, Mathlib tag `v4.35.0-rc3`, commit `c55e6e78`) on **ssh:server-A**, `$SERVER_A_ROOT/lean-projects/lbbcheck`.
Mathlib is reused through symlinks to the compiled packages of `../mathproofs`; nothing was downloaded or rebuilt.
All Lean compilation, all verifier reruns and all proposal computations in this report ran on **ssh:server-A**; ssh:server-B and ssh:server-C were not used.
New in version 2: Level B for the **rectangle, the square with hole and the L-shape**, Level C **cube degree 48**, and checker v2 (see §B.2).

## Summary table

| statement | Lean-checked part | trust base | wall time / peak RSS (server-A) |
|---|---|---|---|
| **A(i)** 37 certified 2D statements `κ ≤ κ0 ⇒ β_low ≤ √((1−κ)/2)` | entire statement | kernel; `propext, Classical.choice, Quot.sound` | 5.4 s (whole file) |
| **A(ii)** 41 enclosed 3D trial bounds `κ ≥ κ_low ⇒ √((1−κ)/2) ≤ β_up` | entire statement | kernel; 3 axioms | (same file) |
| **B-sound** `Lbb.final_step` (Mathlib, over ℝ) | entire theorem | kernel; 3 axioms | 15 s |
| **B-reflect** `LbbCheck.check_sound cp T c : check cp T c = true → PosDef(R_up) ∧ (∀R∈Gram enclosure, R ≤ R_up) ∧ (∀MQ∈Q enclosure, Crit R_up MQ eps)` (checker v2) | entire theorem, including the semantics of the chunked parallel product (`mulABtPar_eq`) and of `dotRow` | kernel; 3 axioms | 12 s |
| **B square** `sqf_n64`, nref 1, κ0 = 15919/25000, 2N = 572 | `CertSqf64.final` from `check_sound` (kernel); `CertSqf64.ok_true` evaluated | kernel + Lean compiler/runtime (`native_decide`; axiom `CertSqf64.ok_true._native.native_decide.ax_1_1`) | 43 s, 7.0 GB |
| **B square** `sqf_n256`, nref 2, κ0 = 3979/6250, 2N = 572 | same | same | 44 s, 7.0 GB |
| **B rectangle** (0,2)×(0,1), `rect_r002`, nref 2, κ0 = 3501/5000, 2N = 2054 | same | same | 25 min 38 s (≈5 cores), 11.1 GB |
| **B square with hole**, `sqh3_r08`, nref 2, κ0 = 4761/5000, 2N = 2600 | same | same | 42 min 26 s (≈5.5 cores), 14.4 GB |
| **B L-shape**, `lsh_r002`, nref 2, κ0 = 1019/1250, 2N = 3016 | same | same | 35 min 30 s (20 tasks, ≈9.7 cores), 16.9 GB |
| **C-d8** cube, κ ≥ 0.689070697130 | entire statement, kernel-checked (`decide +kernel`): admissibility and exact Rayleigh quotient | kernel; 3 axioms | 12 s |
| **C-d16** cube, κ ≥ 0.720518045319 | admissibility in the kernel; quotient arithmetic (`mean0`, `qboundC`) by `native_decide` | kernel + compiler | 21 s |
| **C-d24** cube, κ ≥ 0.731395446879 | same split as d16 | kernel + compiler | 122 s |
| **C-d48** cube, κ ≥ 0.743070318916 | admissibility identities `r1–r4` **and** quotient (`mean0`, `qboundC`) by `native_decide`; the generic Mathlib lemmas (`pderiv_toMv`, `integral_ev`, …) and the deduction of `admissible`/`quotient` from them are kernel-checked | kernel + compiler (axioms `TrialCubeD48.r1…r4/mean0/qboundC._native.native_decide.ax_1_1`) | 364 s (module), 6.7 GB |

The replay build of the whole kernel part (`lake build Lbbcheck`: Level A, FinalStep, Checker v2, Poly3, cube d8/d16/d24) exits 0 in 186 s with 92 `#print axioms` lines.
Every line shows only the 3 standard axioms, except the 6 `native_decide` quotient steps of d16/d24.

## B.1 Verifier reruns with export (server-A)

The export patch is now **streaming** (rows written one at a time) and still only adds lines (100-line diff, 0 removed).
The patched verifier has sha256 `cbe4b5afd3ee3f21102b264de2648e495cf157e4c371f23c202800b17dc21b2f`; it was applied to rev4 with sha256 `f8846e0e…`.
As a regression test, the streaming export rerun of sqf_n64 reproduces the earlier export byte for byte (sha256 `ab9816f8…`).
Each rerun used the same nref, procs, BLAS threads and κ0 as the original. Its log lines for that κ0 are **identical** to the original r4 logs apart from the wall time (compared with `diff`, 14 lines each).

| domain | data file (sha256) | κ0 | corrector sha256 (identical) | verifier Λ_up+ε | wall / PSS peak | export (sha256, size) |
|---|---|---|---|---|---|---|
| rectangle | `rect_r002.npz` (`33e856c5…`) | 3501/5000 | `65972dc0…` | 0.999911390 | 30 min 7 s / 15.9 GB | `73f01b4a48e33a5bbc6ec4314284727e33c26a10b7c55cf7dd3cb3189eafabaf`, 871.1 MB |
| square with hole | `sqh3_r08.npz` (`f83ca4ff…`) | 4761/5000 | `193e81eb…` | 0.999985490 | 70 min 42 s / 18.3 GB | `1a00481fd5d620e0f684f2f784608ea2cf2b828a3b8f6665d9c047928df4f2f2`, 1430.6 MB |
| L-shape | `lsh_r002.npz` (`9eee99a9…`) | 1019/1250 | `4151db51…` | 0.999964076 | 113 min 27 s / 25.7 GB | `abaf172616a1feb87f50c62db4b35706d2f9f343c8e43ad43a572f12f03ec43e`, 1903.6 MB |

## B.2 Checker v2 (what changed, what Lean proves)

- **Untrusted proposal, separate file.** Lean now reads two files.
  - The verifier export (LBBX1) is read byte for byte. From it Lean uses κ0, eps (exact rational), R_mid, R_rad, Q_mid and Q_rad; the export's own F, V and scalar bounds are skipped.
  - A proposal (LBBP1) supplies F', V', δ' and λ'. It is produced by `scripts/prep_proposal.py` (python-flint, exact integers), which forms F' = round(F·V) with entries < 2^60 and V' = I, sets δ' = (isqrt(Σ E²)+1)/2^S, and takes λ' as the Gershgorin bound of F'ᵀ Q_mid F' rounded up.
  - The proposal is **not trusted**: R_up := F'F'ᵀ + δ'I, and every inequality it enters is re-checked by `check`. Lean's R_up is therefore not the verifier's F Fᵀ + δI, but it satisfies the same three conclusions; any R_up with these properties serves the reliability theorem.
- **t = 2^-k search.** `check` accepts if (hA), (hB) of `final_step` hold for some k < 64. Because the coefficient of δ|a|² has room, t of order 1/2 can be used, so the Lean bound max(A,B)+eps is **below** the verifier's Λ_up+ε in every case (exact rationals, `prep_proposal.py` output):

| certificate | Lean bound max(A,B)+eps | verifier Λ_up+ε | margin to 1 (Lean) |
|---|---|---|---|
| sqf_n64, 15919/25000 | 0.957079458 | 0.957095592 | 4.29e-2 |
| sqf_n256, 3979/6250 | 0.926502611 | 0.926516543 | 7.35e-2 |
| rectangle, 3501/5000 | 0.999900656 | 0.999911390 | 9.93e-5 |
| hole, 4761/5000 | 0.999971674 | 0.999985490 | 2.83e-5 |
| L-shape, 1019/1250 | 0.999943402 | 0.999964076 | 5.66e-5 |

- **Speed.** The products use hoisted rows (`dotRow`), skip zeros on either side, put sparse operands first and run in T chunked tasks. With V' = I, only F'F'ᵀ and F'ᵀ(Q F') are dense n³ products. The precompiled `LbbExec` is loaded with `--load-dynlib` (without it, `lake env lean` interprets the code).
- Parsers (`parse2`, `parseP`) are not verified. By definition the certified matrices and polynomials are the ones they return.

Proposal files (on server-A, `data/`):
- `prop_sqf64…` sha256 `9f1af466…`
- `prop_sqf256…` `275ee15d…`
- `prop_rect…` `139135d3…`, 76 MB
- `prop_sqh3…` `217195b0…`
- `prop_lsh…` `8a700dca…`

## C. Cube degree 48
- `TrialCubeD48.lean` is generated by `scripts/gen_levelC.py --strdata`. The four polynomials (2600/2300/2600/2600 terms) are stored as string literals and parsed by the compiled `Poly3.parseP`: elaborating 2600-element list literals did not finish in 30 min.
- The computational core `Poly3Exec` (list polynomials, derivatives, normalisation, exact box integrals) is now a precompiled core-only module. All lemmas about it (`Poly3.lean`) are unchanged and kernel-checked.
- Result: `admissible` (∇h = curl g, div g = 0 as `MvPolynomial (Fin 3) ℚ` identities) and `quotient` (∫(h−m) = 0 and Rayleigh quotient ≥ 0.743070318916 over [−1,1]³, Lebesgue measure). Their only extra axioms are the six `native_decide` axioms of r1–r4, mean0 and qboundC.

## Outside the Lean check (unchanged)
- The Arb enclosures: that the true Gram matrix lies in [R_mid ± R_rad] and the true matrix of Q_R in [Q_mid ± Q_rad].
- eps and the Taylor bound (M2), the multiplier and representer identities, (M5) ⇒ κ ≤ κ0 (reliability track), β² = (1−κ)/2, and convergence.
- The correspondence between the export and the verifier's internal balls (export patch plus identical rerun logs).
- For Level C: that the Rayleigh quotient of an admissible pair bounds κ from below.
- For `native_decide`: the Lean compiler and runtime, GMP, the C compiler of `precompileModules`, and `Task` parallelism.

## Files
- Sources (no `.lake`): `lbbcheck_sources_v2.tar.gz` (Lean files, generators, patched verifier, `prep_proposal.py`, `ref_check.py`, logs).
- Build and run logs: `lbbcheck_build_logs_v2.txt`.
- Large data stays on server-A. Gzip copies are in `run_*/` with sha256 in `run_*/gz.sha256`:
  - rect export gz `7f492c8f…` (402 MB)
  - hole `cf7efd3a…` (661 MB)
  - L-shape `d16e498d…` (879 MB)
  - proposal gz files 33–69 MB
  - The sqf_n64/sqf_n256 exports were saved as artifacts in version 1.

## Not done / departures
1. **Hosts.** Everything ran on ssh:server-A. The new hosts (server-B, server-C) were not used, so no Python environments were set up there.
2. **Proposal F', V', δ', λ'.** Level B for **all five** certificates (including sqf_n64 and sqf_n256, re-run with checker v2) uses an untrusted proposal F' = round(F·V), V' = I, δ', λ' computed from the export by `prep_proposal.py`, instead of the verifier's own F, V, δ, λ1. Lean's R_up = F'F'ᵀ + δ'I therefore differs from the verifier's F Fᵀ + δI. All three conclusions (PosDef, Loewner domination of the Gram enclosure, Crit) are proved for Lean's R_up.
3. **Final inequality.** It is still the sufficient form of (M7) in `Lbb.final_step` (row/column-sum bound for Q, separate Q-radius term, t = 2^-k), not the verifier's exact Λ_up formula. In all five cases it gives a smaller bound than the verifier.
4. **Large data not saved as artifacts.** The exports (0.87–1.9 GB) and proposals stay on server-A in the project directory, with gzip copies and sha256. `c.download` of the 400–900 MB gzip files hung and was stopped. The Lean statements refer to these files on server-A.
5. **Degree 48.** Its admissibility identities, not only the quotient, rely on `native_decide`; kernel evaluation at this size was not attempted, since degree 16 already failed in the kernel at 23 GB. The polynomials are given as strings parsed by compiled code, so the theorem is about the polynomials `parseP` returns from the stored strings.
6. **Only the best certificate per domain.** For the rectangle, hole and L-shape, only the best nref 2 certificate was checked (3501/5000, 4761/5000, 1019/1250). The nref 1 certificates of these domains were not re-checked in Lean.
7. **Accounting.** One earlier interpreter run of degree 48 (list literals) was stopped after about 30 min; a timing test of the d48 literal lists was stopped after about 6 min; a sqf_n64 Lean run without `--load-dynlib` was stopped after 3 min. Peak RSS of each Lean run is given above. The highest concurrent use was the L-shape verifier (25.7 GB PSS) together with the hole Lean run (14.4 GB) and the rectangle runs, all within 90 GB and 24 cores.
