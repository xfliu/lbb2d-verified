# Item I — Application of the certified inf-sup constants: guaranteed Stokes error bounds

## 1. VFEM.jl survey (ssh:server-A, ~/Workspace/Julia_LIB/Lib/VFEM.jl, read-only)
* 75 source files, IntervalArithmetic 1.0.8, generic `T = Float64 | Interval{Float64}`.
* Contents: Lagrange / CR / ECR / CECR / Fujino–Morley assembly (2D, 3D), RT H(div) "hypercircle" auxiliary problem (`rt_hdiv_problem`, `verified_rt_hdiv_problem`, 2D+3D), verified Laplace eigenvalue bounds (CR/Liu `verified_cr_liu_lower`, Lehmann–Goerisch), Schrödinger/Coulomb pipelines.
* **There is no Stokes, Navier–Stokes, pressure, inf-sup, divergence-stability or Newton–Kantorovich code.** grep for stokes|navier|inf-sup|LBB|pressure|brezzi|babuska|kantorovich finds nothing beyond unrelated CSV headers. **β does not enter anywhere in VFEM.jl.**
* Because β does not enter VFEM.jl, the application was built *on top of* it. It follows VFEM's conventions (IntervalArithmetic 1.0.8, run with `--project=VFEM.jl`) and calls VFEM.jl for one rigorous ingredient: the Friedrichs constant on the L-shape and on Ω_H, via `VFEM.verified_cr_liu_lower` on my own exported meshes.

## 2. What was computed
The quantities below are fully guaranteed a posteriori bounds for Taylor–Hood P2/P1 approximations of −Δu+∇p=f, div u=0, u|∂Ω=0:

    |u−u_h|_1 ≤ sqrt(η_R² + η_D²/β0²),   min_c‖p−p_h−c‖ ≤ (η_R + η_D/β0)/β0,
    η_R = ‖σ−∇u_h+p_h I‖ + C_F‖f+div σ‖,   η_D = ‖div u_h‖,

The theorem and proof are in the LaTeX files. σ is a continuous P_kσ tensor field, hence in H(div), obtained by a float least-squares fit. All η's are evaluated in interval arithmetic as exact quadratic forms, with exact rational reference matrices, dyadic vertices and integer data. `isguaranteed` is true for every reported number. Bounds are rounded up.

**Rigorous:** η_D, η_R, E_u, E_p (given β0 ≤ β and C_F ≥ λ1^{-1/2}). **Floating point (not rigorous, labelled):** u_h, p_h and σ coefficients (exact data for the bound), true errors / efficiency indices, and the "ideal-β" value with the certified *upper* bound (not a bound).

Validation:
* An independent collapsed-Gauss float evaluation lies inside the interval enclosures (agreement 1e-12).
* The bound exceeds the true error on all 20 manufactured-solution levels (square 6, rectangle 6, cube 8 runs).
* Mesh conformity was checked through boundary-facet counts.
* No cell has all its vertices on ∂Ω.

## 3. Key numbers (finest mesh; host ssh:server-A for all runs)
| domain | 1/h | cells | β0 (cert.) | |u−u_h|_1 ≤ | ‖p−p_h‖ ≤ | with comparison β (velocity / pressure) | true errors (float) |
|---|---|---|---|---|---|---|---|
| (−1,1)² | 128 | 131072 | 0.426245 | 5.78e−4 | 1.89e−3 | HP 0.38268: 6.23e−4 / 2.24e−3 | 3.22e−4 / 6.00e−5 |
| (0,2)×(0,1) | 128 | 65536 | 0.387220 | 1.44e−4 | 5.19e−4 | HP 0.22975: 2.09e−4 / 1.21e−3 | 8.57e−5 / 2.47e−5 |
| L-shape | 128 | 98304 | 0.303973 | 9.23e−3 | 3.82e−2 | Costabel–Dauge Thm 2.3 0.16018: 1.70e−2 / 1.22e−1 | — |
| Ω_H | 128 | 98304 | 0.154596 | 2.60e−2 | 1.93e−1 | none exists (not star-shaped) | — |
| (−1,1)³ | 12 | 82944 tets | 0.340587 | 1.11e−1 | 4.58e−1 | none available | 4.75e−2 / 6.92e−3 |

* Velocity efficiency: 1.66–1.85 (2D), 1.60–2.32 (cube). Pressure efficiency: 16–46 (2D), 26–121 (cube). The pressure overestimate is intrinsic to residual-type pressure bounds.
* Effect of β:
  * η_D/β0 is 1.3–6.2 × η_R (2D), and η_D/β0² is 49–86 % of the pressure bound.
  * HP/CD instead of the certified β makes the pressure bound 1.19× (square), 2.33× (rectangle) and 3.19× (L) larger; the velocity bound grows 1.08×, 1.46× and 1.83×.
  * Gap to the certified upper β: ≤ 0.22 % (2D), 0.25 % (cube).
* VFEM λ1 lower bounds (rigorous, CR/Liu). L-shape: 9.3620 (h=1/8), 9.5492 (h=1/16, used), 9.6090 (h=1/32). Ω_H: 32.536 (h=1/8), 34.743 (h=1/16, used), 35.424 (h=1/32). The C_F term is < 0.3 % of η_R in 2D, and 40 % in the cube run with the P2 flux.

## 4. Wall times / peak memory (ssh:server-A, /usr/bin/time -v)
| run | threads | wall | peak RSS |
|---|---|---|---|
| square s=4…128 | 8 | 12:54 | 15.2 GB |
| rect s=4…128 | 8 | 4:10 | 5.5 GB |
| L-shape s=4…128 | 8 | 14:36 | 11.4 GB |
| hole s=4…128 | 8 | 6:05 | 9.1 GB |
| cube s=1…8, kσ=2 | 8 | 4:42 | 6.3 GB |
| cube s=1…4, kσ=3 | 8 | 1:52 | 3.8 GB |
| cube s=8, kσ=3 | 16 | 3:08 | 16.2 GB |
| cube s=12, kσ=2 | 16 | 9:21 | 48.8 GB |
| VFEM λ1 h=1/32 (L / Ω_H) | 8 | 4:57 / 4:53 | 16.3 / 17.3 GB |

The budget was respected: at most 24 threads concurrently, peak memory below 80 GB. One redundant phase-1 job ran briefly at 16 threads beside the phase-2 start and was killed after about 1 min. No processes are left running. Working directory: ssh:server-A:$SERVER_A_ROOT/lbbapp/stokes (VFEM.jl untouched).

## 5. Deviations
* VFEM.jl has no Stokes/NS code. The Stokes module was written in my own directory (it reuses VFEM.jl only via `verified_cr_liu_lower` and the IntervalArithmetic conventions), and does not use VFEM's assembly routines.
* **Navier–Stokes existence verification (Liu–Nakao–Oishi) was not carried out.** It is only a remark in the LaTeX.
* The flux is a continuous-Lagrange least-squares field, not an RT equilibrated flux (VFEM's RT solver targets a different right-hand side). It is still rigorous, but probably less sharp than RT equilibration.
* Uniform meshes only. The L-shape and Ω_H bounds therefore converge at the singular rate of about h^0.55; no graded meshes were used.
* Cube: the finest level s=12 uses the P2 flux (P3 at s=12 was not run because of memory/time). P3 was used up to s=8.
* The L-shape and Ω_H use f=(−y,x), which has no exact solution, so there are no efficiency indices there.
* Comparison β: HP for the square and rectangle (valid per Costabel–Dauge Thm 2.2), and my evaluation of Costabel–Dauge Thm 2.3 for the L-shape (centre (−½,−½), ρ=½, R=√(5/2)). Please check this against the paper. No 3D comparison bound was computed.
* VFEM's `verified_cr_liu_lower` uses Liu's CR constant as `interval(0.1893)`. I rely on VFEM's own claim that this constant is rigorous; I did not re-derive it.
* β0 values are taken as given (prevfloat of the quoted decimals) and are not re-certified here.
