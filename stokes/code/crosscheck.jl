# crosscheck.jl -- independent Float64 re-evaluation (collapsed Gauss-Legendre
# quadrature, direct monomial evaluation; no lattice/mass-matrix route) of
# ||div u_h||^2, ||sigma-G||^2, ||f+div sigma||^2 for 2D cases. Diagnostic only.
include(joinpath(@__DIR__, "StokesApost.jl")); using .StokesApost, IntervalArithmetic, Printf, LinearAlgebra
include(joinpath(@__DIR__, "problems.jl"))
const SA = StokesApost

function gl(n)   # Gauss-Legendre on [0,1] via Golub-Welsch
    b = [k / sqrt(4k^2 - 1) for k in 1:n-1]
    E = eigen(SymTridiagonal(zeros(n), b))
    (E.values .+ 1) ./ 2, 2 .* E.vectors[1, :] .^ 2 ./ 2
end
function tri_rule(n)   # Duffy: xi1 = u, xi2 = v(1-u), weight (1-u)
    x, w = gl(n); P = Tuple{Float64,Float64}[]; W = Float64[]
    for i in 1:n, j in 1:n
        push!(P, (x[i], x[j] * (1 - x[i]))); push!(W, w[i] * w[j] * (1 - x[i]))
    end
    P, W
end
function basis_eval(R, xi, a = 0)
    Cf = a == 0 ? Float64.(R.C) : Float64.(SA.deriv_coeffs(R, a))
    mv = [xi[1]^al[1] * xi[2]^al[2] for al in R.monos]
    vec(mv' * Cf)
end
function crosscheck(dom, s, ks, alpha)
    if dom == "square"
        M = mesh2d(s, -s:s-1, -s:s-1, (x, y) -> true); f = PROB_SQUARE_MMS.f
    else
        M = mesh2d(s, -s:s-1, -s:s-1, (x, y) -> !(x > 0 && y > 0)); f = F_ROT2
    end
    kf = maximum(SA.pdeg(P) for P in f)
    RD = refdata(2, 2, ks, kf)
    du = make_dofs(M, RD.Ru); dp = make_dofs(M, RD.Rp); ds = make_dofs(M, RD.Rs)
    U, P, _ = solve_th(M, RD, du, dp, f)
    S = flux_ls(M, RD, du, dp, ds, U, P, f, alpha)
    V = verify(M, RD, du, dp, ds, U, P, S, f)
    pts, W = tri_rule(10)
    fF = [SA.convpoly(Pf, Float64) for Pf in f]
    N = ds.n; qD = 0.0; qS = 0.0; qF = 0.0
    Bu = [[basis_eval(RD.Ru, p, a) for p in pts] for a in 1:2]
    Bp = [basis_eval(RD.Rp, p) for p in pts]
    Bs = [basis_eval(RD.Rs, p) for p in pts]
    Bsd = [[basis_eval(RD.Rs, p, a) for p in pts] for a in 1:2]
    for t in 1:size(M.cells, 1)
        X, J, Ji, adt = SA.geom(M, t, Float64)
        gu = du.l2g[t, :]; gp = dp.l2g[t, :]; gs = ds.l2g[t, :]
        for (q, p) in enumerate(pts)
            x = X[1, :] .+ J * collect(p)
            grad = [sum(Ji[a, e] * dot(Bu[a][q], U[gu, c]) for a in 1:2) for c in 1:2, e in 1:2]
            ph = dot(Bp[q], P[gp])
            qD += W[q] * adt * (grad[1, 1] + grad[2, 2])^2
            for i in 1:2
                dv = 0.0
                for c in 1:2
                    sc = S[(c-1)*N .+ gs, i]
                    sv = dot(Bs[q], sc)
                    G = grad[i, c] - (i == c ? ph : 0.0)
                    qS += W[q] * adt * (sv - G)^2
                    dv += sum(Ji[a, c] * dot(Bsd[a][q], sc) for a in 1:2)
                end
                qF += W[q] * adt * (SA.peval(fF[i], x) + dv)^2
            end
        end
    end
    @printf("%s s=%d ks=%d: divu2 interval=[%.12e,%.12e] quad=%.12e | sigG2 [%.12e,%.12e] quad=%.12e | fd2 [%.12e,%.12e] quad=%.12e\n",
            dom, s, ks, inf(V.divu2), sup(V.divu2), qD, inf(V.sg2), sup(V.sg2), qS, inf(V.fd2), sup(V.fd2), qF)
end
crosscheck("square", 4, 3, 1.0); crosscheck("lshape", 4, 3, 4.0); crosscheck("square", 8, 2, 1.0)
