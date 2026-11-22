import pandas as pd, math, glob, sys, os, re
R = sys.argv[1] if len(sys.argv) > 1 else 'results'
def load():
    dfs = [pd.read_csv(f) for f in glob.glob(f'{R}/**/results_*.csv', recursive=True)]
    for f, d in zip(glob.glob(f'{R}/**/results_*.csv', recursive=True), dfs):
        d['ks'] = int(re.search(r'_ks(\d)', f).group(1))
    df = pd.concat(dfs, ignore_index=True)
    assert df.guaranteed.all()
    return df
def up(x, n=3):        # round UP to n significant digits (for upper bounds)
    if not math.isfinite(x): return '--'
    e = math.floor(math.log10(abs(x))); m = math.ceil(x / 10**(e - n + 1) - 1e-12)
    if m >= 10**n: m //= 10; e += 1
    return f'{m/10**(n-1):.{n-1}f}' + (rf'\cdot10^{{{e}}}' if e != 0 else '')
def fl(x, n=3):        # plain rounding (floating-point diagnostics)
    if not math.isfinite(x): return '--'
    e = math.floor(math.log10(abs(x))); return f'{x/10**e:.{n-1}f}' + (rf'\cdot10^{{{e}}}' if e != 0 else '')
def m(s): return f'${s}$'
df = load()
# best flux degree per (domain,s): smallest Ep among available ks
df = df.sort_values('Ep_cert').groupby(['domain', 's'], as_index=False).first().sort_values(['domain', 's'])
BETA = dict(square=('0.426245', 0.426252, r'0.38268'), rect=('0.387220', 0.387263, r'0.22975'),
            lshape=('0.303973', 0.304078, r'0.16018'), hole=('0.154596', 0.154781, None), cube=('0.340587', 0.3411711, None))
out = []
# Table 1: square convergence
t = df[df.domain == 'square']
out.append(r'''\begin{table}[t]
\caption{Square $(-1,1)^2$, manufactured solution $u=\operatorname{curl}\big((1-x^2)^2(1-y^2)^2\big)$, $p=x^2y$; Taylor--Hood $P_2/P_1$, $h=1/s$.
Guaranteed bounds \eqref{apost} with the certified $\beta_0=0.426245$ and with the Horgan--Payne value $\beta_0=\sin(\pi/8)$; all bounds rounded up.
The true errors (floating point, for comparison only) are $|u-u_h|_1$ and $\min_c\|p-p_h-c\|$; ``eff'' is bound/true error.}\label{tab:app-square}
\centering\small
\begin{tabular}{rllllllll}
\toprule
$s$ & $\eta_R$ & $\eta_D$ & $|u-u_h|_1\le$ & eff & HP & $\|p-p_h\|_{L^2/\R}\le$ & eff & HP\\
\midrule''')
for _, r in t.iterrows():
    out.append(' & '.join([str(r.s), m(up(r.etaR)), m(up(r.etaD)), m(up(r.Eu_cert)), f'{r.Eu_cert/r.true_eu:.2f}', m(up(r.Eu_cmp)),
                           m(up(r.Ep_cert)), f'{r.Ep_cert/r.true_ep:.1f}', m(up(r.Ep_cmp))]) + r'\\')
out.append(r'\bottomrule' + '\n' + r'\end{tabular}' + '\n' + r'\end{table}')
# Table 2: finest mesh, all domains
out.append(r'''\begin{table}[t]
\caption{Guaranteed bounds on the finest mesh for each domain. $\beta_0$: certified lower bound of this paper; comparison: Horgan--Payne (square, rectangle) or Costabel--Dauge \cite[Thm.~2.3]{CostabelDauge} (L-shape, centre $(-\frac12,-\frac12)$, $\rho=\frac12$, $R=\sqrt{5/2}$); for $\Om_H$, which is not star-shaped, no explicit lower bound is available to us.
``gap'' is the relative amount by which the pressure bound would decrease if $\beta_0$ were replaced by the certified \emph{upper} bound of $\beta$, i.e.\ the largest possible improvement from a better value of $\beta$.
Data: manufactured solutions on the square and the rectangle ($u=\operatorname{curl}(x^2(2-x)^2y^2(1-y)^2)$, $p=(x-1)^2(y-\frac12)$); $f=(-y,x)$ on the L-shape and on $\Om_H$.}\label{tab:app-all}
\centering\small
\begin{tabular}{lrlllllll}
\toprule
domain & $1/h$ & $\beta_0$ & $|u-u_h|_1\le$ & $\|p-p_h\|_{L^2/\R}\le$ & gap & comp.\ $\beta$ & $|u-u_h|_1\le$ & $\|p-p_h\|_{L^2/\R}\le$\\
\midrule''')
names = dict(square=r'$(-1,1)^2$', rect=r'$(0,2)\times(0,1)$', lshape='L-shape', hole=r'$\Om_H$', cube=r'$(-1,1)^3$')
for dom in ['square', 'rect', 'lshape', 'hole']:
    t = df[df.domain == dom]
    if t.empty: continue
    r = t.iloc[-1]; b = BETA[dom]
    gap = 1 - r.Ep_betaup / r.Ep_cert
    out.append(' & '.join([names[dom], str(int(r.s)), m(f'{b[0]}'), m(up(r.Eu_cert)), m(up(r.Ep_cert)), m(fl(gap, 2)),
                           m(b[2]) if b[2] else '--', m(up(r.Eu_cmp)) if b[2] else '--', m(up(r.Ep_cmp)) if b[2] else '--']) + r'\\')
out.append(r'\bottomrule' + '\n' + r'\end{tabular}' + '\n' + r'\end{table}')
t = df[df.domain == 'cube']
out.append(r'''\begin{table}[t]
\caption{Cube $(-1,1)^3$, manufactured solution; Taylor--Hood $P_2/P_1$ on $6(2s)^3$ tetrahedra, flux of degree $k_\sigma$, certified $\beta_0=0.340587$. Bounds rounded up; true errors in floating point.}\label{tab:app-cube}
\centering\small
\begin{tabular}{rrrlllllll}
\toprule
$s$ & tetrahedra & $k_\sigma$ & $\eta_R$ & $\eta_D$ & $|u-u_h|_1\le$ & eff & $\|p-p_h\|_{L^2/\R}\le$ & eff\\
\midrule''')
for _, r in t.iterrows():
    out.append(' & '.join([str(r.s), str(int(r.nt)), str(int(r.ks)), m(up(r.etaR)), m(up(r.etaD)), m(up(r.Eu_cert)), f'{r.Eu_cert/r.true_eu:.2f}',
                           m(up(r.Ep_cert)), f'{r.Ep_cert/r.true_ep:.1f}']) + r'\\')
out.append(r'\bottomrule' + '\n' + r'\end{tabular}' + '\n' + r'\end{table}')
open(f'{R}/tables.tex', 'w').write('\n'.join(out) + '\n')
df.to_csv(f'{R}/all_results_best.csv', index=False)
print('\n'.join(out))
