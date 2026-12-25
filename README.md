# The aging spring: renormalisation, time scales, and freeze-out

SymPy-assisted renormalisation (Goldenfeld) analysis of the generalised
aging-spring problem, following Steven Strogatz's challenge:

$$x'' + e^{-\varepsilon t^p}x = 0,\qquad t\ge0,\ \varepsilon>0,\ p>0.$$

**Deliverable:** [`notebooks/aging_spring.ipynb`](notebooks/aging_spring.ipynb)
(executed, with plots and tables). Iceberg method: all logic lives in the
`aging_spring/` package; the notebook calls it and renders the exposition.

## Headline results

- **Finite phase budget:** $\Phi(\infty)=\Gamma(1+1/p)(2/\varepsilon)^{1/p}<\infty$
  for all $p>0$ — finitely many oscillations, $\approx\Phi(\infty)/\pi$ zeros.
- **Naive perturbation** fails at $t\sim\varepsilon^{-1/(p+1)}$ (secular term
  $\varepsilon t^{p+1}\sin t/(2(p+1))$); renormalisation resums it to WKB:
  $x\approx A_0 e^{\varepsilon t^p/4}\cos(\Phi(t)+\phi_0)$.
- **Freeze-out** when $\mu=|\omega'|/\omega^2\sim1$, equivalently $\sim$1 radian
  of phase remains: $t_*\approx\big(\tfrac2\varepsilon\log\tfrac1\varepsilon\big)^{1/p}$,
  well after the stiffness time $\varepsilon^{-1/p}$.
- **Afterwards** $x\sim a+bt$; bounded solutions are codimension-one
  ($p=1$: $x=AJ_0(z)+BY_0(z)$, bounded iff $B=0$).

## Run

```sh
pip install -r requirements.txt
jupyter notebook notebooks/aging_spring.ipynb
# rebuild + execute from scratch:
python build_notebook.py
jupyter nbconvert --to notebook --execute --inplace notebooks/aging_spring.ipynb
python -m pytest tests/ -q
```

## Layout

- `aging_spring/symbolic_checks.py` — SymPy-verified derivations
- `aging_spring/numerics.py` — integration, time scales, sweeps, bounded solutions
- `aging_spring/plots.py` — figures
- `build_notebook.py` — regenerates the notebook
- `tests/` — sanity tests for the scaling claims
