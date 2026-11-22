# StokesApost.jl -- guaranteed a posteriori error bounds for Taylor-Hood (P2/P1)
# approximations of the stationary Stokes problem, using a certified lower
# bound of the inf-sup constant beta.
#
#   -Delta u + grad p = f,  div u = 0  in Omega,  u = 0 on dOmega,
#   beta = inf_q sup_v (q, div v)/(|v|_1 ||q||),  |v|_1 = ||grad v||.
#
# Rigorous part (Interval{Float64}, IntervalArithmetic 1.0.8 as in VFEM.jl):
#   eta_D >= ||div u_h||,
#   eta_R >= ||sigma - G|| + C_F ||f + div sigma||  >=  ||R||_{-1},
#   G = grad u_h - p_h I,  sigma in H(div)^d (continuous P_k tensor field),
#   |u-u_h|_1             <= sqrt(eta_R^2 + eta_D^2/beta^2),
#   ||p-p_h||_{L^2/R}     <= (eta_R + eta_D/beta)/beta.
# Floating point part (not rigorous, not needed to be): the discrete
# solution (u_h,p_h) and the flux coefficients; these are exact data
# (Float64 numbers) for the rigorous evaluation.
#
# All reference-element quantities are exact rationals (Rational{BigInt})
# converted to enclosing intervals.  Mesh vertices are dyadic and exact.
module StokesApost

using LinearAlgebra, SparseArrays, Printf
using IntervalArithmetic
using IntervalArithmetic: Interval, interval, inf, sup

const Q = Rational{BigInt}
const IF = Interval{Float64}

iv(q::Rational) = interval(Float64, q)        # outward-rounded enclosure
iv(x::Integer)  = interval(Float64, x)
iv(x::Float64)  = interval(x)                 # exact point
cv(::Type{IF}, x) = iv(x)
cv(::Type{Float64}, x) = Float64(x)

# ---------------------------------------------------------------------------
# multi-indices and exact reference simplex calculus
# ---------------------------------------------------------------------------
function multi_indices(d::Int, k::Int)
    out = NTuple{d,Int}[]
    for t in 0:k
        for a in Iterators.product(ntuple(_ -> 0:t, d)...)
            sum(a) == t && push!(out, a)
        end
    end
    out
end

# int_{ref simplex} xi^alpha = prod(alpha!)/(|alpha|+d)!
mono_int(a::NTuple{d,Int}) where {d} =
    Q(prod(factorial(big(ai)) for ai in a), factorial(big(sum(a) + d)))

struct LagRef{d}
    k::Int
    monos::Vector{NTuple{d,Int}}
    nodes_b::Vector{NTuple{d,Int}}   # lattice multi-index beta; xi = beta/k
    C::Matrix{Q}                     # phi_i = sum_a C[a,i] xi^monos[a]
end

function lagref(d::Int, k::Int)
    monos = multi_indices(d, k)
    nb = multi_indices(d, k)
    n = length(monos)
    V = Matrix{Q}(undef, n, n)
    for (m, b) in enumerate(nb), (a, al) in enumerate(monos)
        V[m, a] = prod(Q(b[i], k)^al[i] for i in 1:d)
    end
    C = inv(V)
    LagRef{d}(k, monos, nb, C)
end

xi_of(R::LagRef{d}, m) where {d} = ntuple(i -> Q(R.nodes_b[m][i], R.k), d)

# coefficient matrix (rows: monomials of degree <= k) of d/dxi_a phi_j
function deriv_coeffs(R::LagRef{d}, a::Int) where {d}
    n = length(R.monos)
    idx = Dict(m => i for (i, m) in enumerate(R.monos))
    D = zeros(Q, n, n)
    for (s, al) in enumerate(R.monos)
        al[a] == 0 && continue
        t = idx[ntuple(i -> i == a ? al[i] - 1 : al[i], d)]
        for j in 1:n
            D[t, j] += al[a] * R.C[s, j]
        end
    end
    D
end

# exact integral matrix  int (sum_a A[a,i] m_a)(sum_b B[b,j] n_b)
function int_matrix(ma::Vector{NTuple{d,Int}}, A::Matrix{Q},
                    mb::Vector{NTuple{d,Int}}, B::Matrix{Q}) where {d}
    I12 = [mono_int(ntuple(i -> a[i] + b[i], d)) for a in ma, b in mb]
    transpose(A) * I12 * B
end

mass(R1::LagRef, R2::LagRef) = int_matrix(R1.monos, R1.C, R2.monos, R2.C)
mixed_d(R1::LagRef, R2::LagRef, a) = int_matrix(R1.monos, R1.C, R2.monos, deriv_coeffs(R2, a))
stiff(R::LagRef, a, b) = int_matrix(R.monos, deriv_coeffs(R, a), R.monos, deriv_coeffs(R, b))

# evaluation of (derivatives of) basis of R at lattice nodes of S
function eval_mat(R::LagRef{d}, S::LagRef{d}, a::Int = 0) where {d}
    Cf = a == 0 ? R.C : deriv_coeffs(R, a)
    E = zeros(Q, length(S.nodes_b), size(Cf, 2))
    for m in 1:length(S.nodes_b)
        xi = xi_of(S, m)
        for (s, al) in enumerate(R.monos)
            v = prod(xi[i]^al[i] for i in 1:d)
            iszero(v) && continue
            for j in 1:size(Cf, 2)
                E[m, j] += v * Cf[s, j]
            end
        end
    end
    E
end

# ---------------------------------------------------------------------------
# meshes: integer vertex coordinates (x = I/s), simplices
# ---------------------------------------------------------------------------
struct SMesh{d}
    s::Int                      # vertex coords = Ivert/s
    Ivert::Matrix{Int}          # nv x d
    cells::Matrix{Int}          # nt x (d+1)
end
coords(M::SMesh) = M.Ivert ./ M.s

# 2D domain = union of cells [i,i+1]x[j,j+1]/s, i in irange, j in jrange,
# kept if inside(center).  Reflected diagonals (union-jack) by index parity.
function mesh2d(s::Int, irange, jrange, inside)
    vid = Dict{NTuple{2,Int},Int}(); V = NTuple{2,Int}[]; T = NTuple{3,Int}[]
    getv(p) = get!(vid, p) do; push!(V, p); length(V) end
    base = ((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 1))
    for i in irange, j in jrange
        inside((i + 0.5) / s, (j + 0.5) / s) || continue
        rx = isodd(i); ry = isodd(j)
        for tri in base
            ids = map(tri) do (a, b)
                a2 = rx ? 1 - a : a; b2 = ry ? 1 - b : b
                getv((i + a2, j + b2))
            end
            push!(T, ids)
        end
    end
    SMesh{2}(s, [V[k][c] for k in 1:length(V), c in 1:2], [T[k][c] for k in 1:length(T), c in 1:3])
end

# 3D box [i0,i1)x[j0,j1)x[k0,k1) cells, reflected Kuhn (6 tets/cube)
function mesh3d(s::Int, irange, jrange, krange, inside = (x, y, z) -> true)
    vid = Dict{NTuple{3,Int},Int}(); V = NTuple{3,Int}[]; T = NTuple{4,Int}[]
    getv(p) = get!(vid, p) do; push!(V, p); length(V) end
    perms = ((1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1))
    for i in irange, j in jrange, k in krange
        inside((i + 0.5) / s, (j + 0.5) / s, (k + 0.5) / s) || continue
        r = (isodd(i), isodd(j), isodd(k)); o = (i, j, k)
        for pm in perms
            loc = [0, 0, 0]; pts = NTuple{3,Int}[]
            push!(pts, (0, 0, 0))
            for a in pm
                loc[a] = 1; push!(pts, (loc[1], loc[2], loc[3]))
            end
            ids = map(pts) do q
                getv(ntuple(c -> o[c] + (r[c] ? 1 - q[c] : q[c]), 3))
            end
            push!(T, Tuple(ids))
        end
    end
    SMesh{3}(s, [V[k][c] for k in 1:length(V), c in 1:3], [T[k][c] for k in 1:length(T), c in 1:4])
end

# ---------------------------------------------------------------------------
# global P_k lattice numbering + boundary flags
# ---------------------------------------------------------------------------
struct Dofs
    k::Int
    n::Int
    l2g::Matrix{Int}            # nt x nloc
    onbd::BitVector
end

function make_dofs(M::SMesh{d}, R::LagRef{d}) where {d}
    k = R.k; nt = size(M.cells, 1); nloc = length(R.nodes_b)
    key = Dict{NTuple{d,Int},Int}(); l2g = zeros(Int, nt, nloc)
    for t in 1:nt
        vs = M.cells[t, :]
        for (m, b) in enumerate(R.nodes_b)
            kk = ntuple(c -> (k - sum(b)) * M.Ivert[vs[1], c] +
                             sum(b[a] * M.Ivert[vs[a+1], c] for a in 1:d), d)
            l2g[t, m] = get!(key, kk, length(key) + 1)
        end
    end
    n = length(key)
    # boundary facets: facets of exactly one cell
    fcount = Dict{Vector{Int},Int}()
    for t in 1:nt, opp in 1:d+1
        f = sort([M.cells[t, v] for v in 1:d+1 if v != opp])
        fcount[f] = get(fcount, f, 0) + 1
    end
    onbd = falses(n)
    for t in 1:nt, opp in 1:d+1
        f = sort([M.cells[t, v] for v in 1:d+1 if v != opp])
        fcount[f] == 1 || continue
        for (m, b) in enumerate(R.nodes_b)
            lam = opp == 1 ? k - sum(b) : b[opp-1]   # barycentric (times k) of opp vertex
            lam == 0 && (onbd[l2g[t, m]] = true)
        end
    end
    Dofs(k, n, l2g, onbd)
end

# element geometry (Float64 and interval)
function geom(M::SMesh{d}, t, ::Type{T}) where {d,T}
    X = [cv(T, M.Ivert[M.cells[t, v], c]) / cv(T, M.s) for v in 1:d+1, c in 1:d]
    J = [X[a+1, c] - X[1, c] for c in 1:d, a in 1:d]      # x = X0 + J xi
    if d == 2
        dt = J[1, 1] * J[2, 2] - J[1, 2] * J[2, 1]
        adj = [J[2, 2] -J[1, 2]; -J[2, 1] J[1, 1]]
    else
        adj = similar(J)
        for i in 1:3, j in 1:3
            r = [x for x in 1:3 if x != j]; cidx = [x for x in 1:3 if x != i]
            adj[i, j] = (isodd(i + j) ? -one(T) : one(T)) * (J[r[1], cidx[1]] * J[r[2], cidx[2]] - J[r[1], cidx[2]] * J[r[2], cidx[1]])
        end
        dt = J[1, 1] * adj[1, 1] + J[1, 2] * adj[2, 1] + J[1, 3] * adj[3, 1]
    end
    Jinv = adj ./ dt
    return X, J, Jinv, abs(dt)
end
geom_iv(M, t) = (g = geom(M, t, IF); (g[1], g[2], g[3], abs(g[4])))

# polynomial evaluation: list of (exponent tuple, rational coeff)
convpoly(P, ::Type{T}) where {T} = [(e, cv(T, c)) for (e, c) in P]
function peval(P, x::AbstractVector{T}) where {T}
    s = zero(T)
    for (e, c0) in P
        term = c0 isa T ? c0 : cv(T, c0)
        for i in eachindex(e)
            e[i] > 0 && (term *= (T === IF ? pown(x[i], e[i]) : x[i]^e[i]))
        end
        s += term
    end
    s
end
pdeg(P) = isempty(P) ? 0 : maximum(sum(e) for (e, _) in P)
function pderiv(P, a)
    out = similar(P, 0)
    for (e, c) in P
        e[a] == 0 && continue
        push!(out, (ntuple(i -> i == a ? e[i] - 1 : e[i], length(e)), c * e[a]))
    end
    out
end

# ---------------------------------------------------------------------------
# reference data bundle
# ---------------------------------------------------------------------------
struct RefData{d}
    Ru::LagRef{d}; Rp::LagRef{d}; Rs::LagRef{d}; Rf::LagRef{d}; R1::LagRef{d}
    # Float64 assembly
    Su::Matrix{Matrix{Float64}}              # stiff(Ru,a,b)
    Dpu::Vector{Matrix{Float64}}             # int psi_q d_a phi_j
    Mfu::Matrix{Float64}                     # mass(Rf,Ru)
    pint::Vector{Float64}                    # int psi_q
    Ms::Matrix{Float64}; Ss::Matrix{Matrix{Float64}}
    M1s::Matrix{Float64}                     # mass(R1,Rs)
    Mfds::Vector{Matrix{Float64}}            # int phi^f_m d_a phi^s_j
    Edu_1::Vector{Matrix{Float64}}           # d_a phi^u at P1 nodes
    Ep_1::Matrix{Float64}
    # interval verification
    iEdu_1::Vector{Matrix{IF}}; iM1::Matrix{IF}           # div u_h on P1 lattice
    iEdu_s::Vector{Matrix{IF}}; iEp_s::Matrix{IF}; iMs::Matrix{IF}   # G on P_ks lattice
    Rk3::LagRef{d}; iEds_3::Vector{Matrix{IF}}; iM3::Matrix{IF}      # div sigma on P_K3 lattice
end

function refdata(d, ku, ks, kf)
    Ru = lagref(d, ku); Rp = lagref(d, ku - 1); Rs = lagref(d, ks); Rf = lagref(d, max(kf, 1))
    R1 = lagref(d, ku - 1)
    F(A) = Float64.(A); I(A) = iv.(A)
    Su = [F(stiff(Ru, a, b)) for a in 1:d, b in 1:d]
    Dpu = [F(mixed_d(Rp, Ru, a)) for a in 1:d]
    Mfu = F(mass(Rf, Ru))
    pint = F(vec(sum(mass(Rp, Rp), dims = 2)))
    Ms = F(mass(Rs, Rs)); Ss = [F(stiff(Rs, a, b)) for a in 1:d, b in 1:d]
    M1s = F(mass(R1, Rs)); Mfds = [F(mixed_d(Rf, Rs, a)) for a in 1:d]
    Edu_1q = [eval_mat(Ru, R1, a) for a in 1:d]; Ep_1q = eval_mat(Rp, R1)
    K3 = max(kf, ks - 1, 1); Rk3 = lagref(d, K3)
    RefData{d}(Ru, Rp, Rs, Rf, R1, Su, Dpu, Mfu, pint, Ms, Ss, M1s, Mfds,
               F.(Edu_1q), F(Ep_1q),
               I.(Edu_1q), I(mass(R1, R1)),
               [I(eval_mat(Ru, Rs, a)) for a in 1:d], I(eval_mat(Rp, Rs)), I(mass(Rs, Rs)),
               Rk3, [I(eval_mat(Rs, Rk3, a)) for a in 1:d], I(mass(Rk3, Rk3)))
end

# physical lattice points of reference lattice R on element (type T)
const _XI_CACHE = Dict{Any,Any}()
function ref_xi(R::LagRef{d}, ::Type{T}) where {d,T}
    get!(_XI_CACHE, (d, R.k, T)) do
        [[cv(T, Q(R.nodes_b[m][a], R.k)) for a in 1:d] for m in 1:length(R.nodes_b)]
    end::Vector{Vector{T}}
end
function lattice_pts(R::LagRef{d}, X, J, ::Type{T}) where {d,T}
    xi = ref_xi(R, T)
    [ [X[1, c] + sum(J[c, a] * xi[m][a] for a in 1:d) for c in 1:d ] for m in 1:length(xi)]
end

# ---------------------------------------------------------------------------
# Taylor-Hood solve (Float64)
# ---------------------------------------------------------------------------
function solve_th(M::SMesh{d}, RD::RefData{d}, du::Dofs, dp::Dofs, f0) where {d}
    f = [convpoly(P, Float64) for P in f0]
    nt = size(M.cells, 1); nu = length(RD.Ru.nodes_b); np = length(RD.Rp.nodes_b)
    free = findall(!, du.onbd); nfree = length(free)
    fmap = zeros(Int, du.n); fmap[free] = 1:nfree
    NU = d * nfree; NP = dp.n
    Ai = Int[]; Aj = Int[]; Av = Float64[]
    Bi = Int[]; Bj = Int[]; Bv = Float64[]
    F = zeros(NU); m0 = zeros(NP)
    for t in 1:nt
        X, J, Ji, adt = geom(M, t, Float64)
        G = Ji * Ji'
        Kl = adt .* sum(G[a, b] .* RD.Su[a, b] for a in 1:d, b in 1:d)
        gu = du.l2g[t, :]; gp = dp.l2g[t, :]
        pts = lattice_pts(RD.Rf, X, J, Float64)
        for c in 1:d
            fv = [peval(f[c], p) for p in pts]
            Fl = adt .* (RD.Mfu' * fv)
            Bl = adt .* sum(Ji[a, c] .* RD.Dpu[a] for a in 1:d)   # np x nu : int psi_q d_c phi_j
            for j in 1:nu
                fj = fmap[gu[j]]; fj == 0 && continue
                J1 = (c - 1) * nfree + fj
                F[J1] += Fl[j]
                for i in 1:nu
                    fi = fmap[gu[i]]; fi == 0 && continue
                    push!(Ai, (c - 1) * nfree + fi); push!(Aj, J1); push!(Av, Kl[i, j])
                end
                for q in 1:np
                    push!(Bi, gp[q]); push!(Bj, J1); push!(Bv, -Bl[q, j])
                end
            end
        end
        for q in 1:np
            m0[gp[q]] += adt * RD.pint[q]
        end
    end
    A = sparse(Ai, Aj, Av, NU, NU); B = sparse(Bi, Bj, Bv, NP, NU)
    K = [A B' spzeros(NU, 1); B spzeros(NP, NP) sparse(m0); spzeros(1, NU) sparse(m0)' spzeros(1, 1)]
    rhs = [F; zeros(NP + 1)]
    sol = lu(K) \ rhs
    U = zeros(du.n, d)
    for c in 1:d
        U[free, c] = sol[(c-1)*nfree+1:c*nfree]
    end
    P = sol[NU+1:NU+NP]
    return U, P, (nfree = nfree, NU = NU, NP = NP)
end

# ---------------------------------------------------------------------------
# least-squares flux: for each row i, sigma_i in P_ks^d (continuous, no BC)
#   min ||sigma_i - G_i||^2 + alpha ||div sigma_i + f_i||^2
# ---------------------------------------------------------------------------
function flux_ls(M::SMesh{d}, RD::RefData{d}, du::Dofs, dp::Dofs, ds::Dofs,
                 U, P, f0, alpha) where {d}
    f = [convpoly(Pf, Float64) for Pf in f0]
    nt = size(M.cells, 1); ns = length(RD.Rs.nodes_b)
    N = ds.n
    Ii = Int[]; Ij = Int[]; Iv = Float64[]
    RHS = zeros(d * N, d)
    for t in 1:nt
        X, J, Ji, adt = geom(M, t, Float64)
        gs = ds.l2g[t, :]; gu = du.l2g[t, :]; gp = dp.l2g[t, :]
        # D_e[j',j] for x-derivatives: d_e phi = sum_a Ji[a,e] d_a phi
        for e in 1:d, c in 1:d
            Bl = adt .* sum(Ji[a, e] * Ji[b, c] .* RD.Ss[a, b] for a in 1:d, b in 1:d)
            blk = alpha .* Bl
            e == c && (blk = blk .+ adt .* RD.Ms)
            for j in 1:ns, jp in 1:ns
                push!(Ii, (e - 1) * N + gs[jp]); push!(Ij, (c - 1) * N + gs[j]); push!(Iv, blk[jp, j])
            end
        end
        pts = lattice_pts(RD.Rf, X, J, Float64)
        pv = RD.Ep_1 * P[gp]
        for i in 1:d
            fv = [peval(f[i], p) for p in pts]
            ui = U[gu, i]
            for e in 1:d
                Gie = sum(Ji[a, e] .* (RD.Edu_1[a] * ui) for a in 1:d)
                i == e && (Gie = Gie .- pv)
                r1 = adt .* (RD.M1s' * Gie)
                r2 = adt .* sum(Ji[a, e] .* (RD.Mfds[a]' * fv) for a in 1:d)
                RHS[(e-1)*N .+ gs, i] .+= r1 .- alpha .* r2
            end
        end
    end
    A = sparse(Ii, Ij, Iv, d * N, d * N)
    A = (A + A') / 2
    Fc = cholesky(Symmetric(A))
    S = Fc \ RHS                               # (d*N) x d ; column i = row i of sigma
    return S
end

# ---------------------------------------------------------------------------
# rigorous evaluation (Interval{Float64}); threaded over elements
# ---------------------------------------------------------------------------
quadform(Mi::Matrix{IF}, v::Vector{IF}) = (s = zero(IF); for i in eachindex(v), j in eachindex(v); s += v[i] * Mi[i, j] * v[j]; end; s)

function verify(M::SMesh{d}, RD::RefData{d}, du::Dofs, dp::Dofs, ds::Dofs, U, P, S, f0) where {d}
    f = [convpoly(Pf, IF) for Pf in f0]
    ref_xi(RD.Rk3, IF)   # fill cache before threading
    nt = size(M.cells, 1); N = ds.n
    nth = Threads.nthreads()
    accD = fill(zero(IF), nth); accS = fill(zero(IF), nth); accF = fill(zero(IF), nth)
    chunks = collect(Iterators.partition(1:nt, cld(nt, nth)))
    Threads.@threads for ci in 1:length(chunks)
        sD = zero(IF); sS = zero(IF); sF = zero(IF)
        for t in chunks[ci]
            X, J, Ji, adt = geom_iv(M, t)
            gu = du.l2g[t, :]; gp = dp.l2g[t, :]; gs = ds.l2g[t, :]
            Ui = [iv.(U[gu, c]) for c in 1:d]
            Pi = iv.(P[gp])
            # (1) div u_h on P1 lattice (exact, div u_h in P1)
            dv = sum(sum(Ji[a, c] .* (RD.iEdu_1[a] * Ui[c]) for a in 1:d) for c in 1:d)
            sD += adt * quadform(RD.iM1, dv)
            # (2) sigma - G on P_ks lattice; (3) f + div sigma on P_K3 lattice
            pvs = RD.iEp_s * Pi
            pts = lattice_pts(RD.Rk3, X, J, IF)
            for i in 1:d
                divs = fill(zero(IF), length(RD.Rk3.nodes_b))
                for c in 1:d
                    sc = iv.(S[(c-1)*N .+ gs, i])
                    Gic = sum(Ji[a, c] .* (RD.iEdu_s[a] * Ui[i]) for a in 1:d)
                    i == c && (Gic = Gic .- pvs)
                    sS += adt * quadform(RD.iMs, sc .- Gic)
                    divs .+= sum(Ji[a, c] .* (RD.iEds_3[a] * sc) for a in 1:d)
                end
                fv = [peval(f[i], p) for p in pts]
                sF += adt * quadform(RD.iM3, fv .+ divs)
            end
        end
        accD[ci] = sD; accS[ci] = sS; accF[ci] = sF
    end
    sumD = sum(accD); sumS = sum(accS); sumF = sum(accF)
    return (divu2 = sumD, sg2 = sumS, fd2 = sumF)
end

# true errors for manufactured solutions (Float64 diagnostic, NOT rigorous)
function true_errors(M::SMesh{d}, RD::RefData{d}, du::Dofs, dp::Dofs, U, P, uex, pex) where {d}
    kg = maximum(pdeg(pderiv(uex[c], a)) for c in 1:d, a in 1:d)
    Rg = lagref(d, max(kg, 2)); Rq = lagref(d, max(pdeg(pex), 1))
    Eg = [Float64.(eval_mat(RD.Ru, Rg, a)) for a in 1:d]; Mg = Float64.(mass(Rg, Rg))
    Ep = Float64.(eval_mat(RD.Rp, Rq)); Mq = Float64.(mass(Rq, Rq)); wq = vec(sum(Mq, dims = 2))
    duex = [convpoly(pderiv(uex[c], a), Float64) for c in 1:d, a in 1:d]; pex = convpoly(pex, Float64)
    e1 = 0.0; ep2 = 0.0; epm = 0.0; vol = 0.0
    for t in 1:size(M.cells, 1)
        X, J, Ji, adt = geom(M, t, Float64)
        gu = du.l2g[t, :]; gp = dp.l2g[t, :]
        ptg = lattice_pts(Rg, X, J, Float64); ptq = lattice_pts(Rq, X, J, Float64)
        for c in 1:d, e in 1:d
            gh = sum(Ji[a, e] .* (Eg[a] * U[gu, c]) for a in 1:d)
            ge = [peval(duex[c, e], p) for p in ptg]
            v = ge .- gh; e1 += adt * dot(v, Mg * v)
        end
        v = [peval(pex, p) for p in ptq] .- Ep * P[gp]
        ep2 += adt * dot(v, Mq * v); epm += adt * dot(wq, v); vol += adt * sum(wq)
    end
    return sqrt(e1), sqrt(max(ep2 - epm^2 / vol, 0.0))
end

# ---------------------------------------------------------------------------
# final bounds
# ---------------------------------------------------------------------------
function stokes_bounds(V, CF::IF, beta_lo::Float64)
    etaD = sqrt(interval(0.0, sup(V.divu2)))
    sgN = sqrt(interval(0.0, sup(V.sg2)))
    fdN = sqrt(interval(0.0, sup(V.fd2)))
    etaR = sgN + CF * fdN
    b = interval(beta_lo)
    Eu = sqrt(etaR^2 + (etaD / b)^2)
    Ep = (etaR + etaD / b) / b
    return (etaD = sup(etaD), sg = sup(sgN), fd = sup(fdN), etaR = sup(etaR), Eu = sup(Eu), Ep = sup(Ep),
            guaranteed = all(isguaranteed, (V.divu2, V.sg2, V.fd2, CF, etaD, etaR, Eu, Ep)),
            flags = map(isguaranteed, (V.divu2, V.sg2, V.fd2, CF, etaD, etaR, Eu, Ep)))
end

export lagref, refdata, mesh2d, mesh3d, make_dofs, solve_th, flux_ls, verify, true_errors, stokes_bounds, iv, IF, Q, SMesh, coords
end
