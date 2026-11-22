# vfem_lambda1.jl  domain  s
# Rigorous lower bound for lambda_1 (Dirichlet Laplacian) on our own mesh of
# the domain, via VFEM.jl's verified Crouzeix-Raviart / Liu bound
#   lambda_1 >= lambda_h^CR / (1 + (0.1893 h)^2 lambda_h^CR)
# (VFEM.verified_cr_liu_lower; interval CR assembly + Veigs verified eigensolve).
using VFEM, IntervalArithmetic, DelimitedFiles, Printf
include(joinpath(@__DIR__, "StokesApost.jl")); using .StokesApost

function export_mesh(M, dir)
    mkpath(dir); X = coords(M); T = copy(M.cells)
    for t in 1:size(T, 1)      # counter-clockwise orientation
        a, b, c = T[t, :]
        det = (X[b,1]-X[a,1])*(X[c,2]-X[a,2]) - (X[b,2]-X[a,2])*(X[c,1]-X[a,1])
        det < 0 && (T[t, 2] = c; T[t, 3] = b)
    end
    cnt = Dict{Tuple{Int,Int},Int}()
    for t in 1:size(T, 1), (i, j) in ((1, 2), (2, 3), (1, 3))
        e = minmax(T[t, i], T[t, j]); cnt[e] = get(cnt, e, 0) + 1
    end
    el = sort(collect(keys(cnt))); bd = [e for e in el if cnt[e] == 1]
    writedlm(joinpath(dir, "vert.dat"), X, ' ')
    writedlm(joinpath(dir, "tri.dat"), T, ' ')
    writedlm(joinpath(dir, "edge.dat"), [first.(el) last.(el)], ' ')
    writedlm(joinpath(dir, "bd.dat"), [first.(bd) last.(bd)], ' ')
end

dom = ARGS[1]; s = parse(Int, ARGS[2])
M = dom == "lshape" ? mesh2d(s, -s:s-1, -s:s-1, (x, y) -> !(x > 0 && y > 0)) :
    dom == "hole"   ? mesh2d(s, -s:s-1, -s:s-1, (x, y) -> !(abs(x) < 0.5 && abs(y) < 0.5)) :
    dom == "square" ? mesh2d(s, -s:s-1, -s:s-1, (x, y) -> true) : error("domain")
dir = joinpath(pwd(), "mesh_$(dom)_$(s)"); export_mesh(M, dir)
m = mesh2d_load(dir)
# exactness of exported coordinates
@assert maximum(abs.(m.nodes .- coords(M))) == 0.0
t = @elapsed (low, Ch) = verified_cr_liu_lower(m, 1)
@printf("LAMBDA1 %s s=%d nt=%d ne=%d : lambda1 >= %.10f  (interval %s, Ch=%s) [%.1f s]\n",
        dom, s, m.nt, m.ne, inf(low[1]), string(low[1]), string(Ch), t)
