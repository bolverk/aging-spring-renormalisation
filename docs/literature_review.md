# Literature review: what is known, what (if anything) is new here

Equation: $x''+e^{-\varepsilon t^p}x=0$, $t\ge0$, $\varepsilon>0$, $p>0$,
$\omega(t)=e^{-\varepsilon t^p/2}$, $\mu=|\omega'|/\omega^2$.

**Verdict in one line:** every qualitative result in this repo agrees with the
literature and is either textbook or already in Krisner–Troy (2026); nothing
here is a novel *theorem*. The possibly-new content is *framing/synthesis*:
a Goldenfeld-RG treatment of this specific equation (none found), and several
explicit timescale relations (phase budget in Gamma form, $\mu\approx
1/\text{remaining phase}$, $t_*$ at $\mu\approx1/2$, leading-log $t_*$,
naive-breakdown $\varepsilon^{-1/(p+1)}$) that we did not find stated in the
sources searched — each is a short derivation from classical ingredients, so
"apparently unstated" ≠ "deep". Absence claims below are bounded by the
searches listed at the end. Cheng–Wu's original three pages have now been
read in full (see below); Krisner–Troy's HTML page renders only
abstract/figure captions/references to text fetch, so statements about KT
remain based on those plus its reference list.

## Result-by-result classification

| Our result | Status | Source / remark |
|---|---|---|
| Finite zeros, eventual monotonicity ($p=1$) | Known: Cheng–Wu 1970 explicitly | Cheng–Wu eq. (10)–(11): number of oscillations finite, $\approx1/(\pi\varepsilon)$, then $x\sim At+B$ with explicit $A,B$ (sensitive dependence on $\varepsilon$ noted). KT abstract's "previous authors proved" is this. Classical generally: Sturm/Hille–Kneser. |
| Finite zeros, general $p>0$ | Known (classical + KT) | Follows from Hille–Kneser/Sturm for any $q$ decaying faster than $t^{-2}$; KT prove oscillatory-phase structure + threshold for general $p$, small $\varepsilon$. |
| $x\sim a+bt$, $x'\to b$ | Known textbook/classical | $\int^\infty tq\,dt<\infty$ regime (Hille–Sobol dichotomy; Hartman–Wintner asymptotic integration vs $x''=0$). KT state $|x'|\to v>0$ after a late zero. |
| Bounded solutions codimension-one | Known classical; existence in KT | Principal ($\to$ const) vs nonprincipal ($\sim t$) solution theory (Hartman, *ODE*, ch. XI). KT prove existence of bounded solutions; codim-1 is the classical completion. Not an exponential (Coppel) dichotomy — rates $1$ vs $t$. |
| $p=1$ exact $AJ_0(z)+BY_0(z)$, bounded iff $B=0$ | Known: Cheng–Wu 1970, verified in original | Cheng–Wu eqs. (3)–(6): $s=(2/\varepsilon)e^{-\varepsilon t/2}$, exact solution for $x(0)=0,x'(0)=1$, uniform small-$\varepsilon$ form eq. (7). Bounded/rest case noted for special $\varepsilon$ with $J_0(2/\varepsilon)=0$ (oscillator comes to rest); codim-1 in initial data is the classical completion, not stated there. |
| WKB $x\approx A_0\omega^{-1/2}\cos(\Phi+\phi_0)$, amplitude growth $e^{\varepsilon t^p/4}$ | Known textbook | Adiabatic invariant $E/\omega$ (Landau; Strogatz Lecture 24 "Aging Spring and Adiabatic Invariants"); Cheng–Wu eq. (8) verified: both WKB and two-scale give $x\sim e^{\varepsilon t/4}\sin[(2/\varepsilon)(1-e^{-\varepsilon t/2})]$, valid for $\varepsilon e^{\varepsilon t/2}\ll1$; Bender–Orszag ch. 10. |
| $\mu\ll1$ adiabaticity criterion, breakdown $\mu\sim1$ | Known textbook | Standard WKB validity $|k'|\ll k^2$ (Bender–Orszag). No finite turning point here ($q>0$, zero only at $t=\infty$): "turning point at infinity", Airy connection formulas don't apply directly. Corless: backward-error validity horizon $t=-2\ln(\varepsilon/4)/\varepsilon$ at $p=1$. |
| Zero count $\approx\Phi(\infty)/\pi$ | Known classical (leading law) | Wiman–Nehari phase-integral formula (Swanson 1968; Erbe–Hovhannisyan–Peterson 2014); 1-D Weyl counting. Sharp $O(1)$ remainder/phase shift for this family would need error control in the tail — not claimed here. |
| Phase budget $\Phi(\infty)=\Gamma(1+1/p)(2/\varepsilon)^{1/p}$ | $p=1$ equivalent known (Cheng–Wu); general-$p$ Gamma form apparently unstated | Cheng–Wu eq. (10): oscillations $\approx1/(\pi\varepsilon)=\Phi(\infty)/\pi$ at $p=1$, and eq. (8) phase $(2/\varepsilon)(1-e^{-\varepsilon t/2})=\Phi(t)$. Gamma closed form for general $p$ not in KT abstract/captions or Cheng–Wu — trivial integral, new only as headline. |
| Naive perturbation breakdown $\varepsilon^{-1/(p+1)}$ | Apparently unstated for this equation | Cheng–Wu eqs. (14)–(17): Poincaré strained-coordinate method (secular removed) gives $x\sim\sin[t(1-\varepsilon t/4)]$, valid $\varepsilon t\ll1$ — a longer horizon than naive $\varepsilon^{-1/2}$ at $p=1$, and distinct from it. The $p$-dependent naive exponent was not found stated. Elementary derivation. |
| Goldenfeld RG applied to aging spring | Apparently not in literature | Searches `"renormalization group" "aging spring"`, `"Goldenfeld" "aging spring"` found no RG treatment; Cheng–Wu used Poincaré/WKB/two-scale (verified; no RG), KT's 10 references contain no RG/Goldenfeld source and cite Strogatz WKB lecture, Corless treats aging spring (WKB) and Rayleigh (RG) as separate examples. RG-for-ODEs itself: Chen–Goldenfeld–Oono 1994/1996 (incl. RG derivation of WKB $Q^{-1/4}$ = adiabatic invariant, with phase conceded to Liouville–Green variable); Kunihiro 1995–98. Goldenfeld's 1992 book has no ODE-perturbation chapter — cite CGO, not the book, for the method. |
| RG amplitude resums exactly, phase only $O(\varepsilon)$ | Apparently unstated; definition-dependent | CGO derive $A\propto Q^{-1/4}$ as adiabatic invariant (approximation) and concede phase. Our split is a property of the $O(\varepsilon)$ RG flow for this equation; with WKB amplitude definition the envelope is not exact (Corless residual $\varepsilon^2Y/16$ at $p=1$). Present as observation about the derivation, not a physical exactness claim. |
| $\mu\approx1/(\text{remaining phase})$; $\mu=1\Leftrightarrow\sim$1 rad left | Apparently unstated phrasing; one-line Laplace consequence | Exact identity $\mu\cdot\Phi_{\rm rem}\equiv1$ at $p=1$; asymptotic for general $p$. Not found in KT/Cheng–Wu/Strogatz sources checked. |
| KT $t_*$ integral $=1$; Laplace $\sim1/(4\mu^2)$; $t_*$ at $\mu\approx1/2$, $\sim$2 rad left | $t_*$: KT (definition inferred, see below); $\mu\approx1/2$ reading: apparently unstated | KT abstract states existence of $t^*$ with escape property; integral definition $\int_{t_*}^\infty(\eta-t_*)e^{-\varepsilon\eta^p}d\eta=1$ matches their caption values to all printed digits at $p=0.5,1$ ($\varepsilon=0.05$: 151410.5867, 119.8293 — identical to our computed $t_*$). $\mu(t^*)=1/2$ exactly at $p=1$, $\approx0.54$ at $p=0.5,\varepsilon=0.05$: approximate, not a KT claim. Note KT caption $p=1.25$ $t^*\approx32.2968$ vs integral root $31.2968$ — apparent caption typo (off by exactly 1). |
| Leading-log $t_*\sim\big(\frac{2}{p\varepsilon}\log\frac1\varepsilon\big)^{1/p}$ | $p=1$ scale known (Cheng–Wu); general-$p$ form apparently unstated | Cheng–Wu eqs. (18)–(19) verified: "turning point at infinity", important time scale $(1/\varepsilon)\ln(1/\varepsilon)$, and Poincaré/two-scale fail because they assume scale $1/\varepsilon$. No $\varepsilon\to0$ asymptotics in KT abstract/captions. Ours is leading-log only; log-log terms large at moderate $\varepsilon$, esp. $p<1$. |
| $p<1$ initial non-adiabatic layer ($\mu\to\infty$ as $t\to0$) | Standard WKB endpoint breakdown; not in KT | $q'(t)$ singular at 0; Liouville–Green error control fails at endpoint (Olver ch. 6 framework). Layer $t\lesssim\varepsilon^{1/(1-p)}$, phase contribution $\to0$: proof-technical, not a layer in $x(t)$. KT include $p<1$ (decelerated degradation, $p=0.5$ numerics) with no stated initial-layer treatment in accessible text. |
| Regime sequence adiabatic → freeze-out → drift, same all $p$; $p\lessgtr1$ accelerated/decelerated | Known (KT framing) | KT: $p\ge1$ accelerated, $0<p<1$ decelerated degradation; same three advances for general $p>0$. Our timescale table quantifying the sequence is synthesis. |
| Bounded example has one fewer zero (KT captions) | Observed in KT numerics | Pattern in all three KT caption pairs; not stated as theorem in abstract. Consistent with codim-1 separating slope sign. |

## Novelty assessment

- **Novel results (theorems): none.** Finite zeros, drift, bounded
  codim-1, Bessel $p=1$, WKB amplitude/phase, zero-count leading law are
  classical or in Krisner–Troy. This repo does not reprove KT rigorously and
  should not claim to.
- **Possibly novel framing (the actual contribution, such as it is):**
  1. Goldenfeld RG (explicit $\tau$-absorption + flow, SymPy-checked) applied
     to the generalised aging spring — no prior RG treatment found. This is
     exactly what Strogatz's challenge asked for, which suggests it was
     indeed missing.
  2. A unified timescale map separating $t_{\rm naive}\sim
     \varepsilon^{-1/(p+1)}$, stiffness time $\varepsilon^{-1/p}$, KT $t_*$
     ($\mu\approx1/2$, ~2 rad left) and $t_{\mu=1}$ (~1 rad left), with the
     remaining-phase interpretation $\mu\approx1/\Phi_{\rm rem}$ and
     leading-log $t_*$ — none of these relations found stated in the sources
     searched; all are short derivations from classical ingredients.
  3. Explicit phase budget $\Gamma(1+1/p)(2/\varepsilon)^{1/p}$ as the
     organising quantity for zero counts across $p$.
- **What would be genuinely new work:** uniform (matched inner) approximation
  through the freeze-out layer; sharp $O(1)$ zero-count remainder / phase
  shift with tail error control; explicit connection coefficients
  $a(\varepsilon,p),b(\varepsilon,p)$ from initial data; uniformity in $p$
  ($p\to0$, $p\to1$, $p<1$ endpoint correction). None attempted here.
  **Update:** Leander (2026, below) supplies the uniform Bessel inner layer,
  sharp threshold $t_{\rm sharp}$ (last zero of bounded $B$; distinct from
  KT $t_*^{\rm KT}$, which is $\approx0.37\Delta$ later asymptotically),
  final-velocity connection formula to $O(U^{-2})$, ordering-reversal and
  large-$p$ snap results. Reproduced/verified in notebook §9
  (`aging_spring/sharp_threshold.py`): constants, Table 1 (all rows),
  reversal example and snap values all reproduce; proofs not re-derived.

## Sources

- C. Leander (GitHub coreyman317), "When does an aging spring stop
  oscillating? Renormalization and the transition to free motion"
  (25 Dec 2026), https://github.com/coreyman317/aging-spring — response to
  the same Strogatz challenge; discloses multi-model AI authorship
  (Claude, GPT-6.3 Astra, Gemini 4 Neon, prompted by the author), not peer
  reviewed. Repo contains only PDF + LaTeX source, no licence file; this
  repo restates formulas for verification with attribution and copies no
  text/code. Sharp-threshold/inner-layer/velocity/reversal/snap results
  are Leander's; our role is independent reproduction (notebook §9).

- H. Cheng & T. T. Wu, "An aging spring", *Stud. Appl. Math.* **49** (1970)
  183–185. doi:10.1002/sapm1970492183. (Original read in full: exact Bessel
  solution, finite oscillations $\approx1/(\pi\varepsilon)$, $x\sim At+B$,
  WKB = two-scale eq. (8), Poincaré eq. (15), turning point at infinity,
  scale $(1/\varepsilon)\ln(1/\varepsilon)$, rest at $J_0(2/\varepsilon)=0$,
  generalisation $x''+(e^{-\varepsilon t}+a)x=0$ imaginary-order Bessel.)
- E. V. Krisner & W. C. Troy, "New insights into the behavior of the classic
  aging spring problem", *Discrete Contin. Dyn. Syst. A* **46** (2026)
  331–347. doi:10.3934/dcds.2025102.
  https://www.aimsciences.org/article/doi/10.3934/dcds.2025102?viewType=HTML
  (open access CC; HTML text fetch renders abstract/captions/references
  only — body theorems/proofs not fetched; caption $t^*$ values verified
  against integral condition, $p=1.25$ caption off by exactly 1).
- L.-Y. Chen, N. Goldenfeld & Y. Oono, *Phys. Rev. Lett.* **73** (1994) 1311,
  doi:10.1103/PhysRevLett.73.1311; *Phys. Rev. E* **54** (1996) 376,
  doi:10.1103/PhysRevE.54.376. PDF:
  https://math.nyu.edu/~cai/Courses/AsymptoticAnalysis/Chen_PRE_96.pdf
- T. Kunihiro, *Prog. Theor. Phys.* **94** (1995) 503, doi:10.1143/PTP.94.503;
  **97** (1997) 179, doi:10.1143/PTP.97.179, arXiv:hep-th/9609045.
- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization
  Group* (1992) — phase transitions/Ising; **not** the source for ODE RG.
- S. Strogatz, Cornell *Asymptotics and Perturbation Methods* (Spring 2021),
  Lecture 18 "Introduction to WKB Theory", Lecture 24 "Aging Spring and
  Adiabatic Invariants" (titles/metadata verified; no transcript checked).
  KT cite Lecture 18.
- C. M. Bender & S. A. Orszag, *Advanced Mathematical Methods for Scientists
  and Engineers I* (Springer, 1999), ch. 10 WKB.
  https://link.springer.com/book/10.1007/978-1-4757-3069-2
- F. W. J. Olver, *Asymptotics and Special Functions*, ch. 6
  (Liouville–Green, zeros, endpoint singularities).
- P. Hartman, *Ordinary Differential Equations*, ch. XI (principal/
  nonprincipal); P. Hartman & A. Wintner, *Amer. J. Math.* **77** (1955)
  45–86 (asymptotic integration). Hille–Kneser/Hille–Wintner criteria;
  Hille–Sobol $\int tq\,dt$ dichotomy (via Levin's classification).
- C. A. Swanson, *Comparison and Oscillation Theory of Linear Differential
  Equations* (Academic Press, 1968) — Wiman zero-count formula;
  L. Erbe, G. Hovhannisyan & A. Peterson, *Adv. Difference Equ.* 2014:61.
  https://digitalcommons.unl.edu/mathfacpub/123
- R. M. Corless, *Perturbation Methods using Backward Error* (slides, 2024).
  https://rcorless.github.io/Perturbation_methods_using_backward_error__CUNEF_.pdf
- Roy & Alam, slowly varying system with damping (aging-spring similarity,
  Cheng–Wu Bessel attribution).
  https://vjs.ac.vn/index.php/vjmech/article/download/5702/pdf
- T. Belayneh, *The Aging Spring Problem and Bessel's Differential Equation*,
  MSc thesis, Addis Ababa Univ. (2014) — textbook-level $p=1$ treatment.
- DLMF §10.2 (Bessel equation). https://dlmf.nist.gov/10.2

## Addendum: ChatGPT / Grok efforts (assimilated, notebook §10)

Two further AI-assisted efforts — ChatGPT share
https://chatgpt.com/s/cx_6b2df25898bc8191b29150092d6b3723 (manuscript
inaccessible; extracted claims) and Yev Marusenko's Grok page
https://generalized-aging-spring-renormalization-hlpu.pages.grok.bot/
(summary-readable) — were verified independently (SymPy + numerics,
`aging_spring/remaining_phase.py`). Sharp threshold/Bessel layer/
Wronskian velocity/KT Fig. 3 correction duplicate Leander. Clarifying
contribution: remaining-phase centre $z(T)=1$, $\Delta_z=T/(pL)$, layer
$X_{ss}+e^{-2s}X=0$, $t_{\rm sharp}=T-\Delta_z\ln j_{01}+O(\Delta_z/L)$
(no $\sigma$ correction, so coarser than Leander). Their KT improvement
$0.18433\Delta_z$ reconciles with Leander's $0.36866\Delta_L$ via
$\Delta_z/\Delta_L\to2$ (exact at $p=1$). Exact zero count: Prüfer only;
$N=\lceil\Phi_\infty/\pi\rceil$ not exact at moderate $\varepsilon$.
Bounded-case spacing $\Delta\Phi_\infty\to\pi$ asymptotically, not
exactly $\pi$. No new theorem beyond Leander; novelty verdict unchanged.

## Addendum: Long Papers I–IV (assimilated, notebook §11)

Christopher D. Long, Hexagon 2612.07724v1–07727v1 (25 Dec 2026),
github.com/long-mathematics/aging-oscillators (no licence). Provenance:
ChatGPT-generated, AI-assisted checks, no human verification/refereeing
claimed. Paper I varying-order Bessel connection: first correction
$\mathcal C=0.1867155315$ (integral=closed form), prediction sharper
than remaining-phase §10, KT $(1/2,0.05)$ audit bracket reproduced —
verified. Sharp threshold/counting/escape duplicate Leander in content;
general aging laws/transcendence beyond, proof-unverified. Paper II
equidistribution/reversal measure law/Pareto conditional/locked
example/Airy: potentially novel statistics, density CDF verified,
proofs not; arithmetic rests on 2026 preprint, highest risk. Papers
III (systems first-moment/returns/Gram rank, same-eigenvalue examples)
and IV (unitary transport/symplectic connection, rotating example
det $7$ verified): scope extensions, claimed proof-unverified.

## Search scope / caveats

Searched: Cheng–Wu, Krisner–Troy full text/abstract, Strogatz lectures,
Goldenfeld/CGO/Kunihiro RG, `"renormalization group" "aging spring"`,
`"Goldenfeld" "aging spring"`, adiabatic invariant, WKB breakdown,
nonoscillation criteria (Sturm, Hille–Kneser, Hille–Wintner, Nehari,
Atkinson, $\int tq\,dt$), principal/nonprincipal dichotomy, Wiman–Nehari
zero counting, Bessel $p=1$ textbooks, $p\ne1$ generalisations. "Apparently
unstated" means absent from what those searches returned and from the
accessible KT material and Cheng–Wu original (now read) — not a proof of
priority. KT body text (theorems/proofs, exact $t^*$ definition) remains
unfetched via HTML; if it contains $\varepsilon\to0$ asymptotics or an RG
mention, the leading-log/phase-budget/RG rows would need revisiting. Its
reference list (10 items, no RG source) makes an RG treatment unlikely.
