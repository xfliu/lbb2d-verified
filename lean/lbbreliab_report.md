# Lean 4 formalisation of the reliability theorem (matrix-weight certificate, 2D)

Project `$SERVER_A_ROOT/lean-projects/lbbreliab` on `ssh:server-A`. Toolchain `leanprover/lean4:v4.35.0-rc3`, Mathlib tag `v4.35.0-rc3`.
Mathlib is reused through `packagesDir = "../mathproofs/.lake/packages"` in `lakefile.toml`. The `lake-manifest.json` is copied from `mathproofs`; only the package name and `packagesDir` differ.
`lake build --no-build Mathlib` reported `All targets up-to-date (8958 jobs)`: nothing was rebuilt or downloaded.
After all builds, `find ../mathproofs -newer .setup_marker | wc -l` returned **0**: no file of `mathproofs` was modified.
The elan default was not touched, and neither was `lbbcheck`.

**Status.** The clean `lake build` succeeds (8969 jobs, of which 9 are our modules), with no `sorry` or `admit` and no new `axiom`. A grep of the sources finds none.
`#print axioms` was run on 25 declarations, among them all main theorems. Every one depends only on `[propext, Classical.choice, Quot.sound]`.

## 1. Files

| File | Content |
|---|---|
| `LbbReliab/Crit.lean` | **shared interface**: `def Crit` (imports only `Mathlib.Data.Matrix.Mul`, `Mathlib.Basic.Real.Basic`) |
| `LbbReliab/FinDim.lean` | step (3) |
| `LbbReliab/Abstract.lean` | abstract logical core (no measure theory), assembly (7) |
| `LbbReliab/Pointwise.lean` | `qform`, `qdual`; steps (1) and (4) pointwise |
| `LbbReliab/Realify.lean` | `realify : (Fin N → ℂ) → (Fin (N+N) → ℝ)`, `complexify`, `MQofSH`, `QSH_eq` |
| `LbbReliab/L2.lean` | L² helpers, partition lemma, integrated duality (2) |
| `LbbReliab/Cells.lean` | `tpoly`, Young (4) integrated, cell regrouping, `rho`, remainder (5), `Qint`, `Scell`/`Hcell`/`MQcells`, `Qint_eq_MQcells` |
| `LbbReliab/Main.lean` | `qT`, `qTdual`, `cT`, `qnorm`, `gramR`; identity (6); `re_reliability`, phase rotation, **`reliability`**, `kappa_le`, `reliability_cells` |
| `LbbReliab/Paper.lean` | paper form with N complex representers: `gramC`, `realReps`, **`reliability_paper`**, `kappa_le_paper` |
| `AxiomsCheck.lean` | `#print axioms` for 25 declarations, `#print Crit`, `#check` of the main theorems |

## 2. Paper step → Lean declaration

| Paper / audit | Lean | Remarks |
|---|---|---|
| (1) pointwise 2×2 duality `(Re(z x̄))² ≤ q(z) q*(x)` | `pointwise_duality` (Pointwise) | It follows from the Fenchel–Young form `fenchel_young`: `2 Re(z x̄) ≤ q(z) + q*(x)`. That in turn follows from the exact identity `fy_identity`: `q(z)+q*(x)-2Re(z x̄) = q*(κ₀z - conj(wz) - x)`, together with `qdual_nonneg`. Passive and active cases are handled together: `qT = qform κ₀ (wq i)` with `wq i = w_i` on passive and `0` on active triangles (`qT_eq`, `qTdual_eq`, which uses `qdual κ₀ 0 x = |x|²/κ₀`). |
| (1b) positivity `q_i(z) ≥ c_i|z|²` | `qform_ge`, `qform_nonneg`, `cT_eq` | |
| (2) integrated duality, eq. (dual) | `integrated_duality` (L2) | Proved without Cauchy–Schwarz in L²: integrate `2t Re(f k̄) ≤ q(tf) + q*(k)` over each `T_i`, then use the discriminant (`sq_le_of_quadratic`, via Mathlib `discrim_le_zero`). |
| partition `∫_Ω = Σ_i ∫_{T_i}` | `integral_eq_sum_parts` | disjoint, measurable, a.e. cover |
| (3) finite-dimensional lemma | `exists_rep_of_dual`, `exists_rep_of_dual_posDef` (FinDim) | `α := R⁻¹v`. Only invertibility of `R` is needed. |
| (4) cell inequality (Young) | `young_cell` (pointwise), `young_integral` (on `μ.restrict C`) | |
| (5) remainder assembly, overlap bound | `integral_rho`, `remainder_bound` (Cells); remainder bullet in `re_reliability` | `Σ_j a_j ∫_{D_j}|f|² = ∫ ρ|f|²` by linearity over indicators, then `ρ ≤ εc` on each `T_i`. |
| (6) identity (goal) | `identity_goal` (Main), `cells_regroup` (Cells) | From (H-MI) and the partition; active triangles are regrouped into their cells. |
| (7) assembly | `abstract_reliability`, `abstract_reliability'` (Abstract) → `re_reliability` (Main) | |
| (7) phase rotation | `abs_le_of_re_le` (Main) | `u = exp(-i arg(∫f²)/2)` |
| κ = sSup ≤ κ₀ | `kappa_le`, `kappa_le_paper` | `Real.sSup_le`, so no nonemptiness hypothesis is needed. |
| `Q(ℓ) = ℓ̂ᵀ MQ ℓ̂` | `Qint_eq_QSH`, `QSH_eq`, `Qint_eq_MQcells` | `MQcells = MQofSH Scell Hcell` with the block layout of audit (M7), `[[S₁+H₁, -(S₂+H₂)], [H₂-S₂, H₁-S₁]]`. `reliability_cells` uses this to discharge (H-Q). |
| audit (M3)/(M4): 2N real functionals with separate correctors | `reliability` (general real-representer form) | `K : Fin (N+N) → α → ℂ`, `ℓ̂_j(f) = Re ∫ f K̄_j` |
| paper (rep)/(gram): N complex representers, `𝓡(y)` for `y ∈ ℂ^N` | `reliability_paper` | Derived from `reliability` with `K_(0,a) = k_a`, `K_(1,a) = i k_a` (`realReps`, `rep_realReps`, `gramR_realReps`). |

Index convention for `ℝ^(2N)`: `realify c (finSumFinEquiv (Sum.inl a)) = (c a).re` and `realify c (finSumFinEquiv (Sum.inr a)) = (c a).im`. This is `j = s·N + a` with `s = 0` for the real part, as in the audit (M3). `m = N + N`; for numeral `N` this is definitionally `2N`.

## 3. Hypotheses of the final theorem (exact Lean binders of `reliability`)

Analytic lemmas **assumed** (not in scope):
- **(H-MI)** multiplier identity: `(hMI : ∀ f ∈ S, ∫ x, f x ^ 2 ∂μ = ∑ i, w i * ∫ x in T i, f x ^ 2 ∂μ)`
- **(H-Tay)** Taylor lemma: `(hTay : ∀ f ∈ S, ∀ j, ∫ x in C j, ‖f x - tpoly φ idx j (l f) x‖ ^ 2 ∂μ ≤ θ j ^ (2 * p + 4) * ∫ x in D j, ‖f x‖ ^ 2 ∂μ)`
- **(H-Rep)** representers. General form: `(hRep : ∀ f ∈ S, ∀ a, realify (l f) a = (∫ x, f x * conj (K a x) ∂μ).re)`. Paper form in `reliability_paper`: `(hRepC : ∀ f ∈ S, ∀ a, l f a = ∫ x, f x * conj (k a x) ∂μ)`
- **(H-Up)** Gram upper bound, certified numerically. General form: `(hUp : ∀ y, gramR μ T κ0 w passive K y ≤ y ⬝ᵥ (Rup *ᵥ y))`. Paper form: `(hUpC : ∀ y : Fin N → ℂ, gramC μ T κ0 w passive k y ≤ realify y ⬝ᵥ (Rup *ᵥ realify y))`
- **(H-Q)** `(hQ : ∀ c, Qint μ C w parent φ idx η c ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))`. This allows an enclosure `MQ`. It is **proved** with equality when `MQ := MQcells …` (`reliability_cells`).
- **(Crit)** `(hcrit : Crit Rup MQ ε)` — checked by the verifier / `lbbcheck`.

Structural and side hypotheses:
- `(hS2 : ∀ f ∈ S, MemLp f 2 μ)`
- `(hSrot : ∀ f ∈ S, ∀ u : ℂ, ‖u‖ = 1 → (fun x => u * f x) ∈ S)`
- triangles: `(hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T)) (hTc : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i)`
- weights: `(κ0 : ℝ) (hκ0 : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0)`
- cells: `(hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C)) (hCpar : ∀ j, ¬ passive (parent j)) (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)`
- Taylor basis: `(hφ : ∀ j n, MemLp (φ j n) 2 (μ.restrict (C j)))`, `(hDm : ∀ j, MeasurableSet (D j))`
- parameters: `(hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)`
- remainder weight: `(hρ : ∀ i, ∀ x ∈ T i, rho D (fun j => ‖w (parent j)‖ * (1 + 1 / η) * θ j ^ (2 * p + 4)) x ≤ ε * cT κ0 w passive i)`
- representers in L²: `(hK : ∀ a, MemLp (K a) 2 μ)` (paper form `hk`)
- `(hRup : Rup.PosDef)`

The conclusion of `reliability` is `∀ f ∈ S, ‖∫ x, f x ^ 2 ∂μ‖ ≤ κ0 * ∫ x, ‖f x‖ ^ 2 ∂μ`.
The conclusion of `kappa_le` is `sSup {r | ∃ f ∈ S, 0 < ∫ ‖f‖² ∧ r = ‖∫ f²‖ / ∫ ‖f‖²} ≤ κ0`.

## 4. Deviations from the paper statement

1. **ε ≤ 1 is an explicit hypothesis.** The paper's proof uses `(1-ε) αᵀR_upα ≤ (1-ε)‖f‖_q²`, which needs `1-ε ≥ 0`. For `ε > 1` the step fails, and so does the argument: the remainder alone can exceed `‖f‖_q²`. The verifier's decision `Λ_up + ε < 1` implies it, so nothing is lost in practice.
2. `κ₀ > 0` is explicit; the paper implies it through `κ₀ > κ_P ≥ 0`. `ε ≥ 0` and `η > 0` are explicit.
3. Generalisations:
   - any measure space replaces Lebesgue measure;
   - `S` is an arbitrary set with the listed properties;
   - `R_up` need only be invertible in the core lemma (`PosDef` is assumed in the final theorem, as stated);
   - (H-Q) is an inequality, so an upper enclosure of `MQ` is admissible;
   - the representers are the general 2N real ones of the audit (M3), and the paper's N complex ones are the special case `reliability_paper`.
4. Modelling choices:
   - The triangles are pairwise disjoint and cover a.e. The cells are pairwise disjoint, and each active triangle **equals** the union of its cells (exact set equality, not a.e.).
   - The Taylor basis is given as `φ : (j : J) → Fin (d j) → α → ℂ` with an index map `idx j n : Fin N` into the global coefficient vector `ℓ(f) ∈ ℂ^N`.
   - `ρ` is written with indicator functions, `rho D a x = Σ_j (D j).indicator (fun _ => a j) x`, which equals `Σ_{j : x ∈ D_j} a_j`.
5. Not formalised (out of scope, as instructed): proofs of (H-MI), (H-Tay), (H-Rep); `β² = (1-κ)/2`; the Arb enclosures behind (H-Up)/(Crit).
6. Non-vacuity: no concrete non-trivial instance of all hypotheses was built in Lean. The hypotheses are plain `Prop`s and can be satisfied by, e.g., `S = ∅`.

## 5. Interface for the checker track (`Crit.lean`)

```lean
def Crit {m : ℕ} (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, (Rup *ᵥ α) ⬝ᵥ (MQ *ᵥ (Rup *ᵥ α)) ≤ (1 - ε) * (α ⬝ᵥ (Rup *ᵥ α))
```
This is in namespace `LbbReliab`. The final theorems use `m = N + N`.
If the checker certifies `MQ` as an upper bound of the true cell form, (H-Q) in `reliability` is the hypothesis to discharge.
If it certifies an exact cell matrix, `reliability_cells` takes `Crit Rup (MQcells μ C w parent φ idx η) ε` directly.

## 6. `#print axioms` (from axioms.log)

```
'LbbReliab.exists_rep_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.exists_rep_of_dual_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abstract_reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abstract_reliability'' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.fenchel_young' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.pointwise_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.qform_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.young_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.fy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.integrated_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.integral_eq_sum_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.young_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.cells_regroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.QSH_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.Qint_eq_QSH' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.Qint_eq_MQcells' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.identity_goal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abs_le_of_re_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.re_reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.kappa_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.kappa_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Compute record

All compilation ran on `ssh:server-A` as detached `nice -n 10 lake build` jobs, each polled within the 60 s cap. A single lake process ran at a time, each build taking 15–37 s wall time.
No Mathlib rebuild or download took place. At the end, `ps` shows no `lake`/`lean` process of this task.


---

# Phase 2: discharging (H-MI), (H-Tay), (H-Rep) for the mean-zero Bergman space

**Status.** Same project, same toolchain, Mathlib reused unchanged (`MATHPROOFS_CHANGED 0`). The clean `lake build` succeeds (8975 jobs, now 15 own modules).
There is no `sorry` or `admit` and no new `axiom`; the grep is empty. `#print axioms` was run on 49 declarations (25 from phase 1, 24 new). Every one depends only on `[propext, Classical.choice, Quot.sound]`.

## P2.1 New modules

| File | Content |
|---|---|
| `Bergman/Disk.lean` | translation and rotation invariance on disks; `ball_orth` (orthogonality of `z^k z̄^n`, k ≠ n, against any radial weight); `ball_radial` (`∫_{B(0,ρ)} h(|z|) = 2π∫_0^ρ y h(y)`); `ball_moment` (`πρ^{2n+2}/(n+1)`); `ball_moment_psi` (`πR^{2n+2}/((n+1)(n+2))`); `ball_poly_normsq` (finite orthogonal expansion) |
| `Bergman/Taylor.lean` | `tcoef f a n = f^{(n)}(a)/n!`, `tpolyT`; `taylor_hasSum`; `taylor_step`; **`taylor_L2`** (lemma `lem:taylor`) |
| `Bergman/DiskRep.lean` | `repNorm`, `diskMono`; **`disk_rep`** (disk representer identity) |
| `Bergman/IBP.lean` | `dbar`, `dz`; `dbar_of_differentiableAt`; difference quotients; **`ibp_compact`** ((L), compact support) |
| `Bergman/IBPGeneral.lean` | cutoff `η_k`; `dbar_mul` (a.e. product rule); `norm_le_infDist`; **`ibp_lipschitz`** ((L), general Lipschitz `u` vanishing outside a bounded open Ω) |
| `Bergman/Assemble.lean` | `bergman0`; `mult_identity` ((H-MI)); `taylor_inst` + `tpoly_phiB` ((H-Tay)); `rep_disk_inst`, `conj_dz`, `rep_inst` ((H-Rep)); **`reliability_bergman`**, **`kappa_le_bergman`** |

## P2.2 Proof routes (what was needed from Mathlib)

**(Tay) and the disk identity.** These use neither Parseval nor polar coordinates.
- Orthogonality comes from rotation invariance of Lebesgue measure (`rotation`, `LinearIsometryEquiv.measurePreserving`): pick θ with `e^{i(k−n)θ} = −1`.
- Radial moments come from `integral_fun_norm_addHaar` and `Complex.volume_ball`.
- Taylor series: `Complex.hasSum_taylorSeries_on_ball`. The partial sums are uniformly bounded on `closedBall a ρ` (ρ < R), because the series is absolutely summable at a larger radius (`summable_norm_iff`, finite-dimensional). Dominated convergence `N → ∞` then reduces both statements to finite sums.
- The Taylor lemma passes from `ρ < R` to `R` by a limit `ρ ↑ R`, so `f` need only be holomorphic on the **open** disk `B(a,R)`. The cell enters through `closedBall =ᵐ ball` (the sphere is null).

**(L).**
- (i) Compact support: compare `∫ F·D_t u` and `∫ u·D⁻_t F` with `D_t u = [(u(z+t)−u) + i(u(z+it)−u)]/(2t)`. They are equal by translation invariance.
  - As `t → 0` along `𝓝[≠] 0`, dominated convergence and Rademacher (`LipschitzWith.ae_differentiableAt`) give `∫ F ∂̄u`.
  - The other side tends to `∫ u·(−∂̄F) = 0`. The domination is a mean-value bound on a compact thickening of `supp u` inside Ω.
- (ii) General case: cutoff `η_k = min(1, max(0, k·dist(z,Ωᶜ) − 1))` (k-Lipschitz) and the a.e. product rule.
  - The error term is dominated by `2L|F|`, since `|u| ≤ L·dist(z,Ωᶜ)` and `∂̄η_k = 0` where `dist > 2/k`. It tends to 0 pointwise on Ω.
  - No level-set lemma was needed.

**(MI).** Apply (L) with `F = f²` and `u = m`. Then `∂̄m = β_i = 1 − w_i` holds on `interior T_i`, because `m` agrees there with `αz + βz̄ + γ` (`dbar_affine_of_eventually`). Hence it holds a.e. on `T_i` when `|∂T_i| = 0`.

**(Rep).**
- `conj(∂χ) = ∂̄χ̄` (`conj_dz`, via `ContinuousLinearEquiv.comp_fderiv`), so (L) with `u = χ̄` kills the corrector.
- Mean zero kills `γ`.
- `rep_disk_inst` turns the disk term into the Taylor coefficient. The radius `R₀ > R'` it needs is obtained from `closedBall ⊆ Ω` by `IsCompact.exists_thickening_subset_open`.

## P2.3 Exact statement of the final theorem

```lean
def bergman0 (Ω : Set ℂ) : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f Ω ∧ MemLp f 2 (volume.restrict Ω) ∧ ∫ z in Ω, f z = 0}

theorem reliability_bergman
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict Ω), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (κ0 : ℝ) (hκ0 : 0 < κ0) (hpas : ∀ i, passive i → ‖w i‖ < κ0)
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ Ω, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ Ω)
    (p : ℕ) {N : ℕ} (ctr : Fin N → ℂ) (deg : Fin N → ℕ) (sc : Fin N → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin N) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin N → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ Ω)
    (χ : Fin (N + N) → ℂ → ℂ) (Lχ : Fin (N + N) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ Ω, χ j z = 0) (γ : Fin (N + N) → ℂ)
    (η ε : ℝ) (hη : 0 < η) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / η) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ ε * cT κ0 w passive i)
    (Rup : Matrix (Fin (N + N)) (Fin (N + N)) ℝ) (hRup : Rup.PosDef)
    (hUp : ∀ y, gramR (volume.restrict Ω) T κ0 w passive (bergRep ctr deg sc Rr χ γ) y
        ≤ y ⬝ᵥ (Rup *ᵥ y))
    (MQ : Matrix (Fin (N + N)) (Fin (N + N)) ℝ)
    (hQ : ∀ c, Qint (volume.restrict Ω) C w parent (phiB a sc idx) idx η c
        ≤ realify c ⬝ᵥ (MQ *ᵥ realify c))
    (hcrit : Crit Rup MQ ε) :
    ∀ f ∈ bergman0 Ω, ‖∫ x in Ω, f x ^ 2‖ ≤ κ0 * ∫ x in Ω, ‖f x‖ ^ 2 :
    ∀ f ∈ bergman0 Ω, ‖∫ x in Ω, f x ^ 2‖ ≤ κ0 * ∫ x in Ω, ‖f x‖ ^ 2
```
`kappa_le_bergman` has the same hypotheses. Its conclusion is `sSup {s | ∃ f ∈ bergman0 Ω, 0 < ∫_Ω |f|² ∧ s = |∫_Ω f²| / ∫_Ω |f|²} ≤ κ0`.

The auxiliary definitions are verbatim in `reliability_statements.lean`:
- `lB`, `phiB`: `ℓ_b(f) = sc_b·f^{(deg b)}(ctr b)/(deg b)!` and `φ_{j,n}(z) = (z−a_j)^n / sc_{idx j n}`;
- `diskRep`, `bergRep`: `K_j = c_s·conj(sc_a)·D_a − ∂χ_j − γ_j`, with `D_a` the normalised disk representer and `c_s ∈ {1, i}`;
- `dbar`, `dz`, `tcoef`, `rho`, `cT`, `gramR`, `Qint`, `Crit`.

## P2.4 Hypotheses that remain, by kind

**Abstract analytic hypotheses (H-MI), (H-Tay), (H-Rep): none remain.** They are now theorems: `mult_identity`, `taylor_inst` + `tpoly_phiB`, and `rep_inst`.

**Domain:** `IsOpen Ω`, `Bornology.IsBounded Ω`.

**Geometry (data-checkable):**
- triangles: `hTm`, `hTd` (pairwise disjoint), `hTc` (cover Ω up to a null set), `hTfr : ∀ i, volume (frontier (T i)) = 0`;
- cells: `hCm`, `hCd`, `hCpar`, `hCcov`, `hCball : C j ⊆ closedBall (a j) (r j)`, `hDΩ : ball (a j) (Rd j) ⊆ Ω`, `0 ≤ r j < Rd j`;
- representer disks: `hRr : 0 < Rr b`, `hRrΩ : closedBall (ctr b) (Rr b) ⊆ Ω`.

**Multiplier:**
- `hm : LipschitzWith Lm m`, `hm0 : ∀ z ∉ Ω, m z = 0`;
- `hm_aff : ∀ i, ∃ α β γ, (∀ z ∈ T i, m z = α z + β z̄ + γ) ∧ w i = 1 − β`. This is the piecewise-affine data, i.e. the 2×2 linear algebra from the nodal values. The step from nodal values on a triangle to `(α, β, γ)` is **not** formalised.

**Taylor index bookkeeping:** `hsc : sc b ≠ 0`, `hidx_c : ctr (idx j n) = a j`, `hidx_d : deg (idx j n) = n`.

**Correctors:** `hχ : LipschitzWith (Lχ j) (χ j)` and `hχ0 : ∀ z ∉ Ω, χ j z = 0`. Continuous piecewise-quadratic functions vanishing on ∂Ω satisfy this; their Lipschitz property is not formalised.

**Numerical certificate (unchanged from phase 1):**
- `hκ0`, `hpas`;
- `hη`, `hε0`, `hε1`;
- `hρ` (with `θ_j = r_j/Rd_j`, `D_j = B(a_j, Rd_j)`);
- `hRup : Rup.PosDef`;
- `hUp` (Gram bound for the explicit `bergRep`);
- `hQ` (H-Q) for the explicit basis `phiB`;
- `hcrit : Crit Rup MQ ε`.

## P2.5 Deviations and gaps (phase 2)

1. **Representer disks are closed disks inside Ω** (`closedBall (ctr b) (Rr b) ⊆ Ω`), as the phase-2 instructions specify. The paper also allows `R' = R_T` with only the open disk `D(a,R_T) ⊆ Ω`. That case is not covered: it would need one more `ρ ↑ R'` limit in `disk_rep`. The Taylor lemma does use only the open disk.
2. **(MI) data hypothesis** is the affine form of `m` on each closed `T_i` plus `|∂T_i| = 0`, not the nodal values themselves. Deriving `(α, β, γ)` from three nodal values, and showing that a triangle's boundary is null, are not formalised.
3. **(L) is proved for general Lipschitz `u`.** The piecewise-polynomial specialisation is not needed. The Lipschitz property of the concrete piecewise-linear/quadratic `m` and `χ` stays a hypothesis.
4. `S` is the set `bergman0 Ω` of functions on ℂ. Values outside Ω are irrelevant because all integrals are taken with respect to `volume.restrict Ω`.
5. `dbar`/`dz` are defined from `fderiv ℝ`, which is 0 at non-differentiable points. For Lipschitz functions this agrees a.e. with the weak Wirtinger derivatives, and it is the object integrated in `bergRep` and in (L).
6. Non-vacuity of the full hypothesis list is still not machine-checked.

## P2.6 `#print axioms` (all 49)

```
'LbbReliab.exists_rep_of_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.exists_rep_of_dual_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abstract_reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abstract_reliability'' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.fenchel_young' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.pointwise_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.qform_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.young_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.fy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.integrated_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.integral_eq_sum_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.young_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.cells_regroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.remainder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.QSH_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.Qint_eq_QSH' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.Qint_eq_MQcells' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.identity_goal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.abs_le_of_re_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.re_reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.kappa_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.kappa_le_paper' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ball_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ball_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ball_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ball_moment_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ball_poly_normsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.taylor_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.taylor_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.taylor_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.disk_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.dbar_of_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.Dq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ibp_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.dbar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.norm_le_infDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.ibp_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.dbar_affine_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.mult_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.tpoly_phiB' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.taylor_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.rep_disk_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.conj_dz' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.rep_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.reliability_bergman' depends on axioms: [propext, Classical.choice, Quot.sound]
'LbbReliab.kappa_le_bergman' depends on axioms: [propext, Classical.choice, Quot.sound]
```


---

# Phase 3 — joint project `lbbfull` (reliability theorem + checker, end to end)

Project: `$SERVER_A_ROOT/lean-projects/lbbfull` (fresh copies of `lbbreliab` and `lbbcheck`;
originals untouched — 0 files in `mathproofs`, `lbbreliab`, `lbbcheck` newer than the Phase‑3 setup
marker). Lean `v4.35.0-rc3`, Mathlib `c55e6e78` (shared package dir of `mathproofs`).
Clean build (`rm -rf .lake/build; taskset -c 0-7 nice -n 10 lake build`): **Build completed
successfully (8990 jobs), BUILD_EXIT 0, 4:29 wall, peak RSS 7.09 GB** (log: [lbbfull_build.log]({{artifact:f9850626-b32e-41e8-9d7d-b09220e8f3c4}}));
`lake env lean AxiomsCheck.lean`: AX_EXIT 0 (log: [lbbfull_axioms.log]({{artifact:bbe1a723-0505-49ed-8acf-491e75a025e8}}), 33 `#print axioms`).

Libraries: `LbbCommon` (shared `Crit`), `LbbExec` (precompiled executable checker), `Lbbcheck`,
`LbbReliab`, `LbbFull` (new: `EpsEval`, `Bridge`, `Square`, `Sqf64Mesh`, `Sqf64Inst`).

## 3.1 One shared `Crit` (task 1)

`LbbCommon/Crit.lean` is the only declaration of the criterion; `Lbbcheck/Crit.lean` and
`LbbReliab/Crit.lean` only import it:

```lean
def Crit {m : ℕ} (Rup MQ : Matrix (Fin m) (Fin m) ℝ) (eps : ℝ) : Prop :=
  ∀ α : Fin m → ℝ, (Rup *ᵥ α) ⬝ᵥ (MQ *ᵥ (Rup *ᵥ α)) ≤ (1 - eps) * (α ⬝ᵥ (Rup *ᵥ α))
```

Checker conclusion (unchanged, `Lbbcheck/Checker.lean`):

```lean
theorem check_sound (c : Cert) (h : check c = true) :
    (rRup c).PosDef ∧
    (∀ R : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |R i j - rRm c i j| ≤ rRr c i j) →
        ∀ x, x ⬝ᵥ (R *ᵥ x) ≤ x ⬝ᵥ (rRup c *ᵥ x)) ∧
    (∀ MQ : Matrix (Fin c.n) (Fin c.n) ℝ, (∀ i j, |MQ i j - rQm c i j| ≤ rQr c i j) →
        Crit (rRup c) MQ (rEps c))
```

`sqf64_final`/`sqf256_final` are this statement for the two certificates. The reliability theorem's
`hRup` (Loewner domination of the Gram form) and `hcrit` are consumed *literally* from conjuncts 2
and 3; the generic bridge `LbbFull.kappa_le_of_check` (standard axioms only) takes `n = N + N`
and transports along `Fin.cast`. `check_sound` does not export `0 ≤ eps ≤ 1`, so an additional decided
fact `epsOk c = true` (`sqf64EpsOk`, `sqf256EpsOk`, `native_decide`) and `rEps_bounds` supply it.

How the two enclosure hypotheses read (both are *existential in the exported enclosure*):

* (b) `hGram`: ∃ `R` with `|R i j − rRm i j| ≤ rRr i j` such that for all `y`,
  `gramR μ T κ0 w passive (bergRep ctr deg sc Rr χ γ ∘ Fin.cast) y ≤ yᵀ R y`
  (the Gram form of the explicit representers is dominated by a matrix of the exported enclosure);
* (c) `hQenc`: ∃ `MQ` with `|MQ i j − rQm i j| ≤ rQr i j` such that for all `c : Fin 286 → ℂ`,
  `Qint μ C w parent (phiB a sc idx) idx η c ≤ realify(c)ᵀ MQ realify(c)` — dominated form chosen
  because the verifier's H‑part of `Q` uses `wbar_T ≥ |w_T|`.

## 3.2 End-to-end square theorems (task 2)

`squareΩ := {z | z.re ∈ Ioo (-1) 1 ∧ z.im ∈ Ioo (-1) 1}` (open, bounded: `isOpen_squareΩ`,
`isBounded_squareΩ`), `kappaOf Ω := sSup {‖∫_Ω f²‖/∫_Ω‖f‖² : f ∈ bergman0 Ω, ∫_Ω‖f‖² > 0}`.

```lean
theorem square_sqf256_kappa_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → Set ℂ)
    (hTm : ∀ i, MeasurableSet (T i)) (hTd : Pairwise (Disjoint on T))
    (hTc : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, T i) (hTfr : ∀ i, volume (frontier (T i)) = 0)
    (w : ι → ℂ) (passive : ι → Prop) [DecidablePred passive]
    (hpas : ∀ i, passive i → ‖w i‖ < (3979/6250 : ℝ))
    (m : ℂ → ℂ) (Lm : NNReal) (hm : LipschitzWith Lm m) (hm0 : ∀ z ∉ squareΩ, m z = 0)
    (hm_aff : ∀ i, ∃ α β γ : ℂ, (∀ z ∈ T i, m z = α * z + β * conj z + γ) ∧ w i = 1 - β)
    {J : Type*} [Fintype J] (C : J → Set ℂ) (parent : J → ι)
    (hCm : ∀ j, MeasurableSet (C j)) (hCd : Pairwise (Disjoint on C))
    (hCpar : ∀ j, ¬ passive (parent j))
    (hCcov : ∀ i, ¬ passive i → T i = ⋃ j ∈ Finset.univ.filter (fun j => parent j = i), C j)
    (a : J → ℂ) (r Rd : J → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hrR : ∀ j, r j < Rd j)
    (hCball : ∀ j, C j ⊆ closedBall (a j) (r j)) (hDΩ : ∀ j, ball (a j) (Rd j) ⊆ squareΩ)
    (p : ℕ) (ctr : Fin 286 → ℂ) (deg : Fin 286 → ℕ) (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (idx : J → Fin (p + 1) → Fin 286) (hidx_c : ∀ j n, ctr (idx j n) = a j)
    (hidx_d : ∀ j n, deg (idx j n) = n)
    (Rr : Fin 286 → ℝ) (hRr : ∀ b, 0 < Rr b) (hRrΩ : ∀ b, closedBall (ctr b) (Rr b) ⊆ squareΩ)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hρ : ∀ i, ∀ x ∈ T i,
        rho (fun j => ball (a j) (Rd j))
          (fun j => ‖w (parent j)‖ * (1 + 1 / (1/128 : ℝ)) * (r j / Rd j) ^ (2 * p + 4)) x
          ≤ rEps sqf256 * cT (3979/6250 : ℝ) w passive i)
    (hGram : ∃ R : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |R i j - rRm sqf256 i j| ≤ rRr sqf256 i j) ∧
      ∀ y : Fin sqf256.n → ℝ, gramR (volume.restrict squareΩ) T (3979/6250 : ℝ) w passive
        (fun j => bergRep ctr deg sc Rr χ γ (Fin.cast sqf256_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf256.n) (Fin sqf256.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf256 i j| ≤ rQr sqf256 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) C w parent (phiB a sc idx) idx (1/128 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf256_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf256_hn k)))) :
    kappaOf squareΩ ≤ 3979/6250
```

`square_sqf64_kappa_le` is identical with `sqf64`, `15919/25000`, `η = 1/256`.
`square_sqfX_beta_sq` add `(β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2)` and conclude
`(1 - κ0)/2 ≤ β ^ 2` (the identity `β² = (1−κ)/2` is a hypothesis, not formalised).

## 3.3 Discharging (a) for the concrete sqf64 data (task 3)

**Data.** `data/sqf64_mesh.txt` (65 156 integers, 678 336 bytes, sha256
`dffa1e01f3f8f4994f44f5fa9d1a6cfdba42c3fd942de2f319457068242ef4be`) is produced from `sqf_n64.npz` by
`scripts/gen_sqf64_mesh.py` in exact rational arithmetic (byte-identical regeneration verified; the
script also recomputes the verifier's ε and confirms equality with the exported ε ≈ 0.0019753005).
Contents: 1565 vertices `P/2^24`, 3080 triangles, `act` flags (96 active), per‑triangle exact affine
coefficients `α, β, γ` of the multiplier (`w_T = 1 − β_T`), `wbar_T` (verifier's 2^-48 dyadic upper
bound of `|w_T|`), `em_T`, the 96 cells (parent triangle, centre index, `r²`), 22 centres with
`R_int`, `R_rep`, and nodal values `M/2^44`. Read by `include_str`, parsed at run time
(`LbbExec.tokens`).

**Objects** (`LbbFull.Sqf64M`): `triC i := convexHull ℝ (range (vert i))`;
`Tm i := triC i \ ⋃_{k<i} triC k`; `wM i := 1 − β_i`; `pasM i := act i = false`;
`m64 z :=` affine piece `α z + β z̄ + γ` of the first closed triangle containing `z`, `0` if none;
`Cm j := Tm (parent j)` (sqf64 cells are whole active triangles); `aM j` = centre, `RdM j = R_int/2^24`,
`rM j = √r²/2^24`; functional index `b = c·13 + n` (`p = 12`): `ctrB b = centre(b/13)`, `degB b = b % 13`,
`RrB b = R_rep(b/13)/2^24`, `idxM j n = cidx j · 13 + n`.

**Decided checks** (`native_decide`, module `LbbFull.Sqf64Mesh`, ≈ 38 s, 7.0 GB):

| check | content |
|---|---|
| `chkPas` | passive ⇒ `(1−βr)² + βi² < κ0²` |
| `chkWbar` | `0 ≤ wbar_T`, `|w_T|² ≤ wbar_T²` |
| `chkCells` | parents active and in range, parent map injective, every active triangle is a parent |
| `chkBall` | `0 ≤ r²_j < R_int²`, parent vertices within `r_j` of the centre |
| `chkDisk` | `R_int, R_rep > 0`, `|c_x|+R_int ≤ 2^24`, `|c_y|+R_int ≤ 2^24`, `|c|+R_rep < 2^24` (per coordinate) |
| `chkEm` | `em_T ≥ 0` bounds every edge length |
| `chkRho` | `(1+1/η)·Σ_{j : ¬certDisj} wbar_{parent j}(r²_j/R_int²)^14 ≤ eps·c'_T`, `eps` = exported (`sqf64.epsn/epsd`), `c'_T = κ0` (active) / `κ0 − wbar_T` |
| `chkBd` | all vertices in `[−1,1]²`; affine piece vanishes at vertices on `∂[−1,1]²` |
| `chkInterp` | affine piece interpolates the nodal values `M/2^44` (decided; not needed by the final theorem) |

**Soundness lemmas** (all hypotheses of (a) except those listed below are proved):

| hypothesis | proof |
|---|---|
| `hTm`, `hTd`, `hTfr` | closed hulls; first‑index construction; `frontier (Tm i) ⊆ ⋃ frontier(triC k)` + `Convex.addHaar_frontier` |
| `hTc` | from `hcov` (cover by closed triangles) via the minimal-index lemma `exists_Tm` |
| `hpas`, `hm_aff` | `chkPas`; `m64 = aff i` on `Tm i` (first index = i), `wM i = 1 − β_i` by definition |
| `hm0` | **proved**: `Kset = {ℓ z ≤ 1 ∧ (ℓ z = 1 → aff z = 0)}` is convex (face argument) for `ℓ = ±re, ±im`, contains the vertices by `chkBd`, so contains the triangle |
| `hCm`, `hCd`, `hCpar`, `hCcov` | `chkCells` |
| `hr0`, `hrR`, `hCball` | `chkBall`, `chkDisk`; `convexHull_min` into `closedBall` |
| `hDΩ`, `hRr`, `hRrΩ` | `chkDisk` (|re(z−c)|,|im(z−c)| ≤ ‖z−c‖) |
| `hidx_c`, `hidx_d` | `omega` |
| `hρ` | `chkRho` + `certDisj` soundness (hull ⊆ `closedBall(V0, em)` + triangle inequality ⇒ `x ∉ B(c,R)`), `‖w‖ ≤ wbar`, `(r/R)^28 = (r²/R²)^14`, `c'_T ≤ c_T`, `eps ≥ 0` |

**Final statement** (`LbbFull/Sqf64Inst.lean`):

```lean
theorem square_sqf64_kappa_le_mesh
    (hcov : ∀ᵐ x ∂(volume.restrict squareΩ), x ∈ ⋃ i, triC i)
    (Lm : NNReal) (hm : LipschitzWith Lm m64)
    (sc : Fin 286 → ℂ) (hsc : ∀ b, sc b ≠ 0)
    (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal) (hχ : ∀ j, LipschitzWith (Lχ j) (χ j))
    (hχ0 : ∀ j, ∀ z ∉ squareΩ, χ j z = 0) (γ : Fin (286 + 286) → ℂ)
    (hGram : ∃ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) ∧
      ∀ y : Fin sqf64.n → ℝ, gramR (volume.restrict squareΩ) Tm (15919/25000 : ℝ) wM pasM
        (fun j => bergRep ctrB degB sc RrB χ γ (Fin.cast sqf64_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y))
    (hQenc : ∃ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) Cm wM parentN (phiB aM sc idxM) idxM (1/256 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf64_hn k)) ⬝ᵥ (MQ *ᵥ (fun k => realify c (Fin.cast sqf64_hn k)))) :
    kappaOf squareΩ ≤ 15919/25000
```

plus `square_sqf64_beta_sq_mesh` (same hypotheses and `hβ`, conclusion `(1 − 15919/25000)/2 ≤ β^2`).

**Remaining hypotheses after task 3**

1. `hcov` — the closed triangles cover the square a.e. (tiling property of the mesh; would need e.g.
   triangle-area formula + Σ area = 4 + pairwise interior disjointness, not formalised).
2. `hm` — `m64` is Lipschitz (needs conformity of the mesh and agreement of neighbouring affine pieces on
   shared edges; `chkInterp` gives the nodal part, conformity/continuity is not formalised).
3. `sc, hsc` — the verifier's runtime scalings `2^{e_sc[b]}` are not in the npz/export.
4. `χ, Lχ, hχ, hχ0, γ` — correctors (export only records `corrector_sha256`).
5. (b) `hGram`, (c) `hQenc` — integral identities linking the analytic forms to the exported enclosures.

`sqf256`: the end-to-end theorem of task 2 is proved; task 3 was done for sqf64 only (`sqf_n256.npz`
not supplied).

## 3.4 Axioms

| declaration | non-standard axioms (besides `propext`, `Classical.choice`, `Quot.sound`) |
|---|---|
| `Lbb.final_step` | — (standard only) |
| `LbbCheck.check_sound` | — (standard only) |
| `sqf64Ok_true` | `sqf64Ok_true` |
| `sqf256Ok_true` | `sqf256Ok_true` |
| `sqf64_final` | `sqf64Ok_true` |
| `sqf256_final` | `sqf256Ok_true` |
| `sqf64EpsOk` | `sqf64EpsOk` |
| `sqf256EpsOk` | `sqf256EpsOk` |
| `LbbReliab.reliability_bergman` | — (standard only) |
| `LbbReliab.kappa_le_bergman` | — (standard only) |
| `LbbFull.kappa_le_of_check` | — (standard only) |
| `LbbFull.square_sqf256_kappa_le` | `sqf256EpsOk`, `sqf256Ok_true` |
| `LbbFull.square_sqf64_kappa_le` | `sqf64EpsOk`, `sqf64Ok_true` |
| `LbbFull.square_sqf256_beta_sq` | `sqf256EpsOk`, `sqf256Ok_true` |
| `LbbFull.square_sqf64_beta_sq` | `sqf64EpsOk`, `sqf64Ok_true` |
| `LbbFull.Sqf64M.chkInterp_ok` | `LbbFull.Sqf64M.chkInterp_ok` |
| `LbbFull.Sqf64M.chkPas_ok` | `LbbFull.Sqf64M.chkPas_ok` |
| `LbbFull.Sqf64M.chkWbar_ok` | `LbbFull.Sqf64M.chkWbar_ok` |
| `LbbFull.Sqf64M.chkCells_ok` | `LbbFull.Sqf64M.chkCells_ok` |
| `LbbFull.Sqf64M.chkBall_ok` | `LbbFull.Sqf64M.chkBall_ok` |
| `LbbFull.Sqf64M.chkDisk_ok` | `LbbFull.Sqf64M.chkDisk_ok` |
| `LbbFull.Sqf64M.chkEm_ok` | `LbbFull.Sqf64M.chkEm_ok` |
| `LbbFull.Sqf64M.chkRho_ok` | `LbbFull.Sqf64M.chkRho_ok` |
| `LbbFull.Sqf64M.chkBd_ok` | `LbbFull.Sqf64M.chkBd_ok` |
| `LbbFull.Sqf64M.hTd` | — (standard only) |
| `LbbFull.Sqf64M.hTfr` | — (standard only) |
| `LbbFull.Sqf64M.hm_aff` | — (standard only) |
| `LbbFull.Sqf64M.hm0` | `LbbFull.Sqf64M.chkBd_ok` |
| `LbbFull.Sqf64M.hCcov` | `LbbFull.Sqf64M.chkCells_ok` |
| `LbbFull.Sqf64M.hCball` | `LbbFull.Sqf64M.chkBall_ok` |
| `LbbFull.Sqf64M.hρ` | `sqf64EpsOk`, `LbbFull.Sqf64M.chkBall_ok`, `LbbFull.Sqf64M.chkDisk_ok`, `LbbFull.Sqf64M.chkEm_ok`, `LbbFull.Sqf64M.chkRho_ok`, `LbbFull.Sqf64M.chkWbar_ok` |
| `LbbFull.square_sqf64_kappa_le_mesh` | `sqf64EpsOk`, `sqf64Ok_true`, `LbbFull.Sqf64M.chkBall_ok`, `LbbFull.Sqf64M.chkBd_ok`, `LbbFull.Sqf64M.chkCells_ok`, `LbbFull.Sqf64M.chkDisk_ok`, `LbbFull.Sqf64M.chkEm_ok`, `LbbFull.Sqf64M.chkPas_ok`, `LbbFull.Sqf64M.chkRho_ok`, `LbbFull.Sqf64M.chkWbar_ok` |
| `LbbFull.square_sqf64_beta_sq_mesh` | `sqf64EpsOk`, `sqf64Ok_true`, `LbbFull.Sqf64M.chkBall_ok`, `LbbFull.Sqf64M.chkBd_ok`, `LbbFull.Sqf64M.chkCells_ok`, `LbbFull.Sqf64M.chkDisk_ok`, `LbbFull.Sqf64M.chkEm_ok`, `LbbFull.Sqf64M.chkPas_ok`, `LbbFull.Sqf64M.chkRho_ok`, `LbbFull.Sqf64M.chkWbar_ok` |

Trusted base beyond Lean's kernel: the `native_decide` evaluations listed (compiled code, as for the
checker track). The data parsed from the `include_str` files are not evaluated by the kernel.

## 3.5 Deviations

* Extra decided fact `epsOk` (0 ≤ ε ≤ 1), because `check_sound` does not export it.
* `η` is a literal (1/256, 1/128) taken from the export json — `Cert` has no η field.
* (c) stated in dominated form `∃ MQ` (verifier uses `wbar_T`).
* Triangles are half-open (`Tm`), and `m64` takes the first containing closed triangle. That choice is
  harmless for the a.e. statements but makes `hm` (Lipschitz) depend on conformity.
* Triangles with `w_T = 0` (neither lossy nor active in the verifier) are `pasM` here. That is
  consistent: `c_T = κ0 − wbar_T = κ0`.

## 3.6 Phase 3 files

* [lbbfull_src.tar.gz]({{artifact:757d47a0-912e-4b08-9db5-78324f270ab6}}) — sources (without `.lake` and without the two 62–63 MB export files, whose
  sha256 are in `data/SHA256SUMS`: sqf64 `ab9816f8…af330`, sqf256 `a5628fb7…cdf3b5`), incl.
  `data/sqf64_mesh.txt`, `scripts/gen_sqf64_mesh.py`.
* [lbbfull_build.log]({{artifact:f9850626-b32e-41e8-9d7d-b09220e8f3c4}}) — clean build log.
* [lbbfull_axioms.log]({{artifact:bbe1a723-0505-49ed-8acf-491e75a025e8}}) — `#print axioms` / `#check` output.
* [gen_sqf64_mesh.py]({{artifact:62b4c33b-b735-4449-b6d2-e50ab8898eec}}) — data generator (exact rationals).


---

# Phase 4 (item G(i)+(ii)) — mesh facts discharged, sqf64 and sqf256 end to end

Project `lbbfull` (server-A). Clean rebuild (`rm -rf .lake/build`, `taskset -c 0-7 nice -n 10 lake build`):
**Build completed successfully (8999 jobs), BUILD_EXIT 0, 9:04 wall, peak single-process RSS
7.12 GB**. The summed Pss sampled every 2 s peaked at 10.0 GB; the sampler counted all same-user
lean/lake processes, so this is an upper bound. `lake env lean AxiomsCheck.lean`: AX_EXIT 0,
64 `#print axioms`. Host: ssh:server-A only. Lean v4.35.0-rc3, Mathlib `c55e6e78`.

Module times (clean build): MeshGeneral 10 s · Sqf64Mesh 45 s · Sqf256Mesh 66 s · Sqf64Cover 23 s ·
Sqf256Cover 231 s · CertSqf64Eval/CertSqf256Eval 178 s each.

## 4.1 General lemmas (`LbbFull/MeshGeneral.lean`, no data, standard axioms only)

```lean
theorem lipschitzWith_of_closed_cover {F : Type*} [PseudoMetricSpace F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : ι → Set ℂ) (hK : ∀ k, IsClosed (K k)) (hcov : ∀ x, ∃ k, x ∈ K k)
    (f : ℂ → F) (L : NNReal) (hf : ∀ k, LipschitzOnWith L f (K k)) : LipschitzWith L f
```
The proof uses no convexity of the pieces. It chains along the segment `[z,w]` by strong induction
over the finite family, using that each piece's preimage on `[0,1]` is closed.

```lean
theorem pair_cert {P Q : Set ℂ} {a b c a2 b2 c2 : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hP : ∀ p ∈ P, lin a b p ≤ c) (hQ : ∀ q ∈ Q, c ≤ lin a b q)
    (hP2 : ∀ p ∈ P, lin a b p = c → lin a2 b2 p ≤ c2)
    (hQ2 : ∀ q ∈ Q, lin a b q = c → c2 ≤ lin a2 b2 q) :
    volume (convexHull ℝ P ∩ convexHull ℝ Q) = 0 ∧
    convexHull ℝ P ∩ convexHull ℝ Q ⊆
      convexHull ℝ {p ∈ P | lin a b p = c ∧ lin a2 b2 p = c2} ∩
        convexHull ℝ {q ∈ Q | lin a b q = c ∧ lin a2 b2 q = c2}
```
This is a two-step separating-line certificate: the intersection is null (subset of a line), and it
lies in the hulls of the "face" vertex sets. Agreement of affine pieces on the intersection then
follows from `eq_on_hull`.

```lean
theorem cover_of_area {ι : Type*} [Fintype ι] (v : ι → Fin 3 → ℂ)
    (hsq : ∀ i k, |(v i k).re| ≤ 1 ∧ |(v i k).im| ≤ 1)
    (hnull : ∀ i j, i ≠ j →
      volume (convexHull ℝ (range (v i)) ∩ convexHull ℝ (range (v j))) = 0)
    (harea : 8 ≤ ∑ i, |cross3 (v i)|) :
    sqO ⊆ ⋃ i, convexHull ℝ (range (v i))
```
Proof sketch:
1. Each closed triangle contains an affine image of `Δ0 = {x,y≥0, x+y≤1}`, of volume
   `|det|·vol Δ0` (`addHaar_image_linearMap`, determinant computed in `basisOneI`).
2. The closed square lies in two such images of determinant 4.
3. Hence `vol(S \ U) = 0`, so `sqO \ U` is open and null, and therefore empty.

## 4.2 Executable checks (`LbbMeshExec.lean`, core Lean, `precompileModules = true`)

`pairOk m i j` searches over the candidate first directions: the 2 axes and the 6 edge normals of
both triangles, each in both orientations. The candidate second directions are `0` and `±` the
tangent. For each candidate it checks:
1. weak separation `max_i ℓ ≤ c ≤ min_j ℓ` (all vertices);
2. the second-level separation on the faces;
3. either the face of `j` is empty, or every face vertex of `i` is a vertex of `j` (global vertex index).

`allPairs m` checks all pairs `i < j`. Soundness is proved per mesh (`sepC_sound` → `pair_cert`).
Before compiling, an independent Python simulation of the same search found no failing pair:
52 744 (sqf64) and 708 636 (sqf256) bounding-box-overlapping pairs.

## 4.3 Discharged for both certificates

| fact | sqf64 | sqf256 |
|---|---|---|
| mesh data | 3080 triangles, 1565 vertices; `sqf64_mesh.txt` sha256 `dffa1e01…` | 12296 triangles, 6173 vertices; `sqf256_mesh.txt` sha256 `08b18779f8195736e2bd41074581cc35b70ad85b5bef3c73d4a5f2f9465ff2a2` (258 692 tokens) |
| generator (exact ℚ) reproduces exported ε | yes (≈1.97530e-3) | yes (≈8.72295e-3) |
| Phase-3 checks (pas, wbar, cells, ball, disk, em, ρ, bd, interp) | `native_decide` ✓ | `native_decide` ✓ (κ0 = 3979/6250, η = 1/128, ε = `sqf256.epsn/epsd`) |
| `pairsX_ok` (all pairs, native) | ✓ (≈4.7 M pairs) | ✓ (≈75.6 M pairs) |
| `chkArea` `∑|cross| ≥ 8·2^48` | ✓ (equality holds) | ✓ (equality holds) |
| `pairX` null intersections + conformity of the affine pieces | proved | proved |
| `coverX` (`squareΩ ⊆ ⋃ triC`, **everywhere**) ⇒ old `hcov` | proved | proved |
| `mX_lipschitz : LipschitzWith LmX mX`, `LmX = ∑_T (‖α_T‖+‖β_T‖)` | proved | proved |
| `hm0` (`m = 0` off the square) | proved (Phase 3) | proved |

`square_sqf256_kappa_le_mesh` (the sqf256 analogue of the Phase-3 theorem) and `Sqf256Inst` were
obtained from the sqf64 files by mechanical substitution of the constants (sizes, offsets, κ0, η,
`1+1/η = 129`, certificate name). Every substituted constant was checked, and Lean re-proves
everything.

## 4.4 Final statements (`LbbFull/Final.lean`)

```lean
def Enc_sqf64 : Prop :=
  ∃ (sc : Fin 286 → ℂ) (χ : Fin (286 + 286) → ℂ → ℂ) (Lχ : Fin (286 + 286) → NNReal)
    (γ : Fin (286 + 286) → ℂ),
    (∀ b, sc b ≠ 0) ∧ (∀ j, LipschitzWith (Lχ j) (χ j)) ∧ (∀ j, ∀ z ∉ squareΩ, χ j z = 0) ∧
    (∃ R : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |R i j - rRm sqf64 i j| ≤ rRr sqf64 i j) ∧
      ∀ y : Fin sqf64.n → ℝ, gramR (volume.restrict squareΩ) Sqf64M.Tm (15919/25000 : ℝ) Sqf64M.wM Sqf64M.pasM
        (fun j => bergRep Sqf64M.ctrB Sqf64M.degB sc Sqf64M.RrB χ γ (Fin.cast sqf64_hn j)) y ≤ y ⬝ᵥ (R *ᵥ y)) ∧
    (∃ MQ : Matrix (Fin sqf64.n) (Fin sqf64.n) ℝ,
      (∀ i j, |MQ i j - rQm sqf64 i j| ≤ rQr sqf64 i j) ∧
      ∀ c : Fin 286 → ℂ, Qint (volume.restrict squareΩ) Sqf64M.Cm Sqf64M.wM Sqf64M.parentN
          (phiB Sqf64M.aM sc Sqf64M.idxM) Sqf64M.idxM (1/256 : ℝ) c
        ≤ (fun k => realify c (Fin.cast sqf64_hn k)) ⬝ᵥ
            (MQ *ᵥ (fun k => realify c (Fin.cast sqf64_hn k))))

theorem square_sqf64_kappa_le_enc (h : Enc_sqf64) : kappaOf squareΩ ≤ 15919/25000
theorem square_sqf64_beta_sq_enc (h : Enc_sqf64) (β : ℝ) (hβ : β ^ 2 = (1 - kappaOf squareΩ) / 2) :
    (1 - 15919/25000) / 2 ≤ β ^ 2
```
`Enc_sqf256` / `square_sqf256_kappa_le_enc` / `square_sqf256_beta_sq_enc` are the same with
`Sqf256M`, `sqf256`, `3979/6250`, `η = 1/128`. Unbundled forms are `square_sqfX_kappa_le_full`
(hypotheses `sc hsc χ Lχ hχ hχ0 γ hGram hQenc`).

**What remains (exactly):** `Enc_sqfX`. It consists of:
1. existence of the oracle objects `sc` (≠ 0), `χ` (Lipschitz, zero off the square) and `γ`;
2. (b) the Gram form of the representers is dominated by a matrix in the exported Gram enclosure;
3. (c) the cell form `Q` is dominated by a matrix in the exported `Q` enclosure.

Everything else, including all mesh geometry, is proved. The finite facts rely on `native_decide`.

**Why χ, γ, sc are not concrete.** The verifier's correctors are continuous P2 functions on the
red refinement. The coefficient arrays (`Xr`, `Xi`, `sx`, `e_sc`) exist only inside the verifier
run; the export records only their sha256 (export logs: sqf64 `(24737, 572)` integer arrays, sha256
`3fd6e8c8…94dcdb`; sqf256 `(393665, 572)`, sha256 `adf872f0…c542ad`). That is about 28 M resp.
450 M integers, which is not in the npz/export and is not practical to ingest via `include_str`.
`lipschitzWith_of_closed_cover` applies to them verbatim once per-piece Lipschitz bounds are
available, but without the coefficient data, `hχ` and `hχ0` remain part of `Enc`.

## 4.5 Axioms (new declarations; besides `propext`, `Classical.choice`, `Quot.sound`)

| declaration | extra axioms (`…._native.native_decide.ax_1_1` abbreviated) |
|---|---|
| `LbbFull.MeshGen.lipschitzWith_of_closed_cover` | — (standard only) |
| `LbbFull.MeshGen.pair_cert` | — (standard only) |
| `LbbFull.MeshGen.cover_of_area` | — (standard only) |
| `LbbFull.Sqf64M.pairs64_ok` | `Sqf64M.pairs64_ok` |
| `LbbFull.Sqf64M.chkArea_ok` | `Sqf64M.chkArea_ok` |
| `LbbFull.Sqf64M.pair64` | `Sqf64M.chkInterp_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.Sqf64M.cover64` | `Sqf64M.chkArea_ok`, `Sqf64M.chkBd_ok`, `Sqf64M.chkInterp_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.Sqf64M.m64_lipschitz` | `Sqf64M.chkArea_ok`, `Sqf64M.chkBd_ok`, `Sqf64M.chkInterp_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.square_sqf64_kappa_le_full` | `sqf64EpsOk`, `sqf64Ok_true`, `Sqf64M.chkArea_ok`, `Sqf64M.chkBall_ok`, `Sqf64M.chkBd_ok`, `Sqf64M.chkCells_ok`, `Sqf64M.chkDisk_ok`, `Sqf64M.chkEm_ok`, `Sqf64M.chkInterp_ok`, `Sqf64M.chkPas_ok`, `Sqf64M.chkRho_ok`, `Sqf64M.chkWbar_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.Sqf256M.chkInterp_ok` | `Sqf256M.chkInterp_ok` |
| `LbbFull.Sqf256M.chkPas_ok` | `Sqf256M.chkPas_ok` |
| `LbbFull.Sqf256M.chkWbar_ok` | `Sqf256M.chkWbar_ok` |
| `LbbFull.Sqf256M.chkCells_ok` | `Sqf256M.chkCells_ok` |
| `LbbFull.Sqf256M.chkBall_ok` | `Sqf256M.chkBall_ok` |
| `LbbFull.Sqf256M.chkDisk_ok` | `Sqf256M.chkDisk_ok` |
| `LbbFull.Sqf256M.chkEm_ok` | `Sqf256M.chkEm_ok` |
| `LbbFull.Sqf256M.chkRho_ok` | `Sqf256M.chkRho_ok` |
| `LbbFull.Sqf256M.chkBd_ok` | `Sqf256M.chkBd_ok` |
| `LbbFull.Sqf256M.hm0` | `Sqf256M.chkBd_ok` |
| `LbbFull.Sqf256M.hρ` | `sqf256EpsOk`, `Sqf256M.chkBall_ok`, `Sqf256M.chkDisk_ok`, `Sqf256M.chkEm_ok`, `Sqf256M.chkRho_ok`, `Sqf256M.chkWbar_ok` |
| `LbbFull.square_sqf256_kappa_le_mesh` | `sqf256EpsOk`, `sqf256Ok_true`, `Sqf256M.chkBall_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkCells_ok`, `Sqf256M.chkDisk_ok`, `Sqf256M.chkEm_ok`, `Sqf256M.chkPas_ok`, `Sqf256M.chkRho_ok`, `Sqf256M.chkWbar_ok` |
| `LbbFull.Sqf256M.pairs256_ok` | `Sqf256M.pairs256_ok` |
| `LbbFull.Sqf256M.chkArea_ok` | `Sqf256M.chkArea_ok` |
| `LbbFull.Sqf256M.pair256` | `Sqf256M.chkInterp_ok`, `Sqf256M.pairs256_ok` |
| `LbbFull.Sqf256M.cover256` | `Sqf256M.chkArea_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkInterp_ok`, `Sqf256M.pairs256_ok` |
| `LbbFull.Sqf256M.m256_lipschitz` | `Sqf256M.chkArea_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkInterp_ok`, `Sqf256M.pairs256_ok` |
| `LbbFull.square_sqf256_kappa_le_full` | `sqf256EpsOk`, `sqf256Ok_true`, `Sqf256M.chkArea_ok`, `Sqf256M.chkBall_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkCells_ok`, `Sqf256M.chkDisk_ok`, `Sqf256M.chkEm_ok`, `Sqf256M.chkInterp_ok`, `Sqf256M.chkPas_ok`, `Sqf256M.chkRho_ok`, `Sqf256M.chkWbar_ok`, `Sqf256M.pairs256_ok` |
| `LbbFull.square_sqf64_kappa_le_enc` | `sqf64EpsOk`, `sqf64Ok_true`, `Sqf64M.chkArea_ok`, `Sqf64M.chkBall_ok`, `Sqf64M.chkBd_ok`, `Sqf64M.chkCells_ok`, `Sqf64M.chkDisk_ok`, `Sqf64M.chkEm_ok`, `Sqf64M.chkInterp_ok`, `Sqf64M.chkPas_ok`, `Sqf64M.chkRho_ok`, `Sqf64M.chkWbar_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.square_sqf64_beta_sq_enc` | `sqf64EpsOk`, `sqf64Ok_true`, `Sqf64M.chkArea_ok`, `Sqf64M.chkBall_ok`, `Sqf64M.chkBd_ok`, `Sqf64M.chkCells_ok`, `Sqf64M.chkDisk_ok`, `Sqf64M.chkEm_ok`, `Sqf64M.chkInterp_ok`, `Sqf64M.chkPas_ok`, `Sqf64M.chkRho_ok`, `Sqf64M.chkWbar_ok`, `Sqf64M.pairs64_ok` |
| `LbbFull.square_sqf256_kappa_le_enc` | `sqf256EpsOk`, `sqf256Ok_true`, `Sqf256M.chkArea_ok`, `Sqf256M.chkBall_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkCells_ok`, `Sqf256M.chkDisk_ok`, `Sqf256M.chkEm_ok`, `Sqf256M.chkInterp_ok`, `Sqf256M.chkPas_ok`, `Sqf256M.chkRho_ok`, `Sqf256M.chkWbar_ok`, `Sqf256M.pairs256_ok` |
| `LbbFull.square_sqf256_beta_sq_enc` | `sqf256EpsOk`, `sqf256Ok_true`, `Sqf256M.chkArea_ok`, `Sqf256M.chkBall_ok`, `Sqf256M.chkBd_ok`, `Sqf256M.chkCells_ok`, `Sqf256M.chkDisk_ok`, `Sqf256M.chkEm_ok`, `Sqf256M.chkInterp_ok`, `Sqf256M.chkPas_ok`, `Sqf256M.chkRho_ok`, `Sqf256M.chkWbar_ok`, `Sqf256M.pairs256_ok` |

No `sorryAx` appears anywhere in the axiom log.

## 4.6 Deviations / notes

* Correctors and scalings are not discharged. They are bundled into `Enc_sqfX` together with the
  enclosures, because their data are not exported (see 4.4).
* The sqf256 modules were generated by substitution from the sqf64 modules (checked constant by
  constant; Lean re-proves all statements).
* The pair check runs as compiled native code (`precompileModules`). Its trust is the same as the
  other `native_decide` uses.
* Integrity: `mathproofs` and `lbbreliab` are unchanged (0 files newer than the Phase-3 marker).
  `lbbcheck` has 158 newer files, all written by the parallel checker track (a running
  `lake build Lbbcheck.TrialCubeD48` on cores 8–15). This track does not write there.
* The memory sampler would have issued `pkill -f 'lake build'` for all same-user processes above
  22 GB. It never triggered (max 10.0 GB); I note it because it was not scoped to my processes only.
* Python simulation and data generation for sqf256 (≈2 min) ran on the local machine. Every certified
  result comes from the Lean build on server-A.

## 4.7 Phase 4 files

* [lbbfull_src.tar.gz]({{artifact:04b3e0cc-b371-41d3-ae6a-e5369c562d09}}) (v2) — sources incl. `LbbMeshExec.lean`,
  `LbbFull/MeshGeneral.lean`, `Sqf64Cover`, `Sqf256Mesh/Inst/Cover`, `Final`, `data/sqf256_mesh.txt`,
  `data/SHA256SUMS` (export txt files excluded; their sha256 are listed there).
* [lbbfull_build.log]({{artifact:9869f92c-475b-48b1-ba45-b79600c480d1}}) (v2) — clean build.
* [lbbfull_axioms.log]({{artifact:7a02880a-8630-4bd9-af3c-0aac05a04033}}) (v2) — `#print axioms` / `#check` / `#print Enc_*`.
* [lbbfull_pss.log]({{artifact:89207776-d263-4b01-b598-2f5fb30d8b89}}) — Pss-sum samples of the clean build.
* Generator (unchanged, used for sqf256 too): [gen_sqf64_mesh.py]({{artifact:62b4c33b-b735-4449-b6d2-e50ab8898eec}}).
