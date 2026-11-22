# run_case.jl  domain  s1,s2,...  ks  alpha1,alpha2,...  [lambda1_lower_for_CF]
# Writes one line per (s) to results_<domain>_ks<ks>.csv (best alpha), with all
# rigorous quantities rounded up (sup of interval enclosures).
include(joinpath(@__DIR__, "StokesApost.jl")); using .StokesApost, IntervalArithmetic, Printf, LinearAlgebra
include(joinpath(@__DIR__, "problems.jl"))

dom = ARGS[1]
slist = parse.(Int, split(ARGS[2], ","))
ks = parse(Int, ARGS[3])
alphas = parse.(Float64, split(ARGS[4], ","))
lam_cli = length(ARGS) >= 5 ? parse(Float64, ARGS[5]) : NaN

ivpi = interval(pi)
# certified beta lower bounds (decimal values already rounded down; prevfloat for safety)
# comparison lower bounds: Horgan-Payne / Costabel-Dauge Thm 2.3, beta >= sin(psi/2),
#   psi = pi/2 - arccos(rho/R) (coincides with HP sin(omega/2) for square & rectangle)
cd_bound(rho, R) = inf(sin((ivpi / interval(2) - acos(interval(rho) / sqrt(interval(R)))) / interval(2)))  # R passed squared
cfg = Dict(
  "square" => (d = 2, mesh = s -> mesh2d(s, -s:s-1, -s:s-1, (x, y) -> true),
               f = PROB_SQUARE_MMS.f, uex = PROB_SQUARE_MMS.u, pex = PROB_SQUARE_MMS.p,
               lam1 = ivpi^2 / interval(2), lamsrc = "exact pi^2/2",
               beta = 0.426245, beta_up = 0.426252, beta_cmp = cd_bound(1.0, 2.0), cmpname = "HP sin(pi/8)"),
  "rect"   => (d = 2, mesh = s -> mesh2d(s, 0:2s-1, 0:s-1, (x, y) -> true),
               f = PROB_RECT_MMS.f, uex = PROB_RECT_MMS.u, pex = PROB_RECT_MMS.p,
               lam1 = ivpi^2 * interval(5) / interval(4), lamsrc = "exact 5pi^2/4",
               beta = 0.387220, beta_up = 0.387263, beta_cmp = cd_bound(0.5, 1.25), cmpname = "HP sin(atan(1/2)/2)"),
  "lshape" => (d = 2, mesh = s -> mesh2d(s, -s:s-1, -s:s-1, (x, y) -> !(x > 0 && y > 0)),
               f = F_ROT2, uex = nothing, pex = nothing,
               lam1 = isnan(lam_cli) ? ivpi^2 / interval(2) : interval(lam_cli),
               lamsrc = isnan(lam_cli) ? "monotonicity pi^2/2" : "VFEM verified CR/Liu lower bound",
               beta = 0.303973, beta_up = 0.304078, beta_cmp = cd_bound(0.5, 2.5), cmpname = "Costabel-Dauge Thm2.3 c=(-1/2,-1/2)"),
  "hole"   => (d = 2, mesh = s -> mesh2d(s, -s:s-1, -s:s-1, (x, y) -> !(abs(x) < 0.5 && abs(y) < 0.5)),
               f = F_ROT2, uex = nothing, pex = nothing,
               lam1 = isnan(lam_cli) ? ivpi^2 / interval(2) : interval(lam_cli),
               lamsrc = isnan(lam_cli) ? "monotonicity pi^2/2" : "VFEM verified CR/Liu lower bound",
               beta = 0.154596, beta_up = 0.154781, beta_cmp = NaN, cmpname = "none (not star-shaped)"),
  "cube"   => (d = 3, mesh = s -> mesh3d(s, -s:s-1, -s:s-1, -s:s-1),
               f = PROB_CUBE_MMS.f, uex = PROB_CUBE_MMS.u, pex = PROB_CUBE_MMS.p,
               lam1 = ivpi^2 * interval(3) / interval(4), lamsrc = "exact 3pi^2/4",
               beta = 0.340587, beta_up = 0.3411711, beta_cmp = NaN, cmpname = "none computed"),
  "cube_rot" => (d = 3, mesh = s -> mesh3d(s, -s:s-1, -s:s-1, -s:s-1),
               f = F_ROT3, uex = nothing, pex = nothing,
               lam1 = ivpi^2 * interval(3) / interval(4), lamsrc = "exact 3pi^2/4",
               beta = 0.340587, beta_up = 0.3411711, beta_cmp = NaN, cmpname = "none computed"),
)
C = cfg[dom]; d = C.d
CF = interval(1) / sqrt(C.lam1)
kf = maximum(StokesApost.pdeg(P) for P in C.f)
RD = refdata(d, 2, ks, kf)
out = joinpath(pwd(), "results_$(dom)_ks$(ks).csv")
newfile = !isfile(out)
io = open(out, "a")
newfile && println(io, "domain,s,h,nt,nfree_u,np,nflux,alpha,etaD,sigG,fdiv,CF,etaR,Eu_cert,Ep_cert,Eu_cmp,Ep_cmp,Eu_betaup,Ep_betaup,true_eu,true_ep,guaranteed,t_th,t_flux,t_verify,bdry_only_cells")
println("domain=$dom d=$d ks=$ks kf=$kf CF<=$(sup(CF)) ($(C.lamsrc)) beta_lo=$(C.beta) beta_cmp=$(C.beta_cmp) [$(C.cmpname)] threads=$(Threads.nthreads())")
flush(stdout)
for s in slist
    t0 = time()
    M = C.mesh(s)
    du = make_dofs(M, RD.Ru); dp = make_dofs(M, RD.Rp); ds = make_dofs(M, RD.Rs)
    # cells all of whose vertices lie on the boundary (TH quality check)
    d1 = make_dofs(M, RD.R1)
    nbo = count(t -> all(d1.onbd[d1.l2g[t, :]]), 1:size(M.cells, 1))
    t1 = time()
    U, P, info = solve_th(M, RD, du, dp, C.f)
    tth = time() - t1
    best = nothing; tfl = 0.0; tver = 0.0
    for al in alphas
        t2 = time(); S = flux_ls(M, RD, du, dp, ds, U, P, C.f, al); tfl += time() - t2
        t3 = time(); V = verify(M, RD, du, dp, ds, U, P, S, C.f); tver += time() - t3
        b = stokes_bounds(V, CF, prevfloat(C.beta))
        @printf("  s=%d alpha=%.3g etaD=%.6e sigG=%.6e fdiv=%.6e etaR=%.6e Eu=%.6e Ep=%.6e guar=%s\n", s, al, b.etaD, b.sg, b.fd, b.etaR, b.Eu, b.Ep, b.guaranteed)
        flush(stdout)
        if best === nothing || b.Ep < best[2].Ep
            best = (al, b, V)
        end
    end
    al, b, V = best
    bc = isnan(C.beta_cmp) ? nothing : stokes_bounds(V, CF, prevfloat(C.beta_cmp))
    bu = stokes_bounds(V, CF, C.beta_up)   # NOT a bound: what the exact beta could give at best
    te_u, te_p = C.uex === nothing ? (NaN, NaN) : true_errors(M, RD, du, dp, U, P, C.uex, C.pex)
    nt = size(M.cells, 1)
    @printf(io, "%s,%d,%.10g,%d,%d,%d,%d,%.4g,%.6e,%.6e,%.6e,%.6e,%.6e,%.6e,%.6e,%s,%s,%.6e,%.6e,%.6e,%.6e,%s,%.2f,%.2f,%.2f,%d\n",
            dom, s, 1 / s, nt, info.nfree, info.NP, d * ds.n, al, b.etaD, b.sg, b.fd, sup(CF), b.etaR, b.Eu, b.Ep,
            bc === nothing ? "NaN" : @sprintf("%.6e", bc.Eu), bc === nothing ? "NaN" : @sprintf("%.6e", bc.Ep),
            bu.Eu, bu.Ep, te_u, te_p, b.guaranteed, tth, tfl, tver, nbo)
    flush(io)
    @printf("DONE s=%d nt=%d best alpha=%.3g Eu=%.6e Ep=%.6e true=(%.4e,%.4e) wall=%.1fs (TH %.1f, flux %.1f, verify %.1f) bdry-only cells=%d\n",
            s, nt, al, b.Eu, b.Ep, te_u, te_p, time() - t0, tth, tfl, tver, nbo)
    flush(stdout)
end
close(io)
println("ALL_DONE")
