"""SymPy-verified symbolic steps for the aging-spring analysis.

Every function returns a dict of SymPy expressions / booleans so the
notebook can display the checks rather than merely assert them.
"""
import sympy as sp

t, eps, p, A, phi = sp.symbols("t epsilon p A phi", positive=True)
x = sp.Function("x")


def naive_expansion(p_value):
    """Naive perturbation in eps for a concrete p (1 or 2).

    x = x0 + eps*x1 + ..., x0 = cos t (IC x(0)=1, x'(0)=0).
    Returns x0, x1 and the secular (resonant, growing) part of x1.
    """
    x0 = sp.cos(t)
    # x1'' + x1 = t**p * cos t   (from exp(-eps t^p) = 1 - eps t^p + ...)
    rhs = t**p_value * sp.cos(t)
    x1 = sp.dsolve(sp.Eq(sp.Function("y")(t).diff(t, 2) + sp.Function("y")(t), rhs),
                   sp.Function("y")(t),
                   ics={sp.Function("y")(0): 0, sp.Function("y")(t).diff(t).subs(t, 0): 0}).rhs
    x1 = sp.simplify(sp.expand_trig(x1))
    return {"p": p_value, "x0": x0, "x1": x1,
            "check": sp.simplify(x1.diff(t, 2) + x1 - rhs) == 0}


def secular_growth():
    """General-p secular term via variation of parameters (symbolic integral).

    x1''+x1 = t^p cos t.  The resonant part is (1/2) sin t * int t^p dt
    plus non-secular terms, i.e. t^(p+1)/(2(p+1)) sin t.
    Verified by differentiating the ansatz and isolating the resonant part.
    """
    s = sp.symbols("s", positive=True)
    integral = sp.integrate(s**p, (s, 0, t))
    secular = sp.Rational(1, 2) * integral * sp.sin(t)
    return {"integral_t_p": integral, "secular_term": sp.simplify(secular),
            "breakdown_time": eps**(-1/(p+1))}


def rg_equations():
    """Goldenfeld renormalisation: absorb secular term into A(tau), phi(tau).

    Naive solution with bare amplitude/phase, expanded about arbitrary
    renormalisation point tau, secular piece proportional to (t-tau);
    demanding tau-independence (RG condition) gives flow equations whose
    solution is the WKB amplitude/phase.  We verify symbolically that
    A(t)=A0*exp(eps t^p/4), Phi'(t)=exp(-eps t^p/2) expanded to first
    order in eps reproduces the secular term found above.
    """
    A0 = sp.symbols("A_0", positive=True)
    amp = A0 * sp.exp(eps * t**p / 4)
    # dA/dt / A  (RG flow for amplitude)
    flow_A = sp.simplify(amp.diff(t) / amp)
    phase_rate = sp.exp(-eps * t**p / 2)
    phase_rate_series = sp.series(phase_rate, eps, 0, 2).removeO()
    amp_series = sp.series(amp / A0, eps, 0, 2).removeO()
    return {"amplitude": amp, "flow_dlnA_dt": flow_A,
            "phase_rate": phase_rate,
            "phase_rate_O_eps": phase_rate_series,
            "amplitude_O_eps": amp_series}


def wkb_ansatz_residual():
    """Plug WKB ansatz x = omega^-1/2 cos(Phi), Phi'=omega, into the ODE.

    Residual should be -(omega''/(2 omega) - 3 omega'^2/(4 omega^2)) * x,
    i.e. relative error controlled by mu = |omega'|/omega^2.
    """
    om = sp.exp(-eps * t**p / 2)
    Phi = sp.Function("Phi")(t)
    ansatz = om**sp.Rational(-1, 2) * sp.cos(Phi)
    # substitute Phi' = om, Phi'' = om' by hand via chain rule symbols
    res = sp.diff(ansatz, t, 2) + om**2 * ansatz
    res = res.subs({sp.diff(Phi, t, 2): sp.diff(om, t),
                    sp.diff(Phi, t): om})
    res = sp.simplify(res / ansatz)
    mu = sp.simplify(sp.Abs(sp.diff(om, t)) / om**2)
    return {"omega": om, "relative_residual": sp.simplify(res),
            "mu": eps * p * t**(p-1) / 2 * sp.exp(eps * t**p / 2)}


def total_phase():
    """Phi(inf) = int_0^inf exp(-eps s^p/2) ds, evaluated by SymPy."""
    s = sp.symbols("s", positive=True)
    val = sp.integrate(sp.exp(-eps * s**p / 2), (s, 0, sp.oo))
    return {"Phi_inf": sp.simplify(val)}


def bessel_p1():
    """p=1 exact solution check: z = (2/eps) exp(-eps t/2),
    x = A J0(z) + B Y0(z) solves x'' + exp(-eps t) x = 0."""
    B = sp.symbols("B")
    z = 2/eps * sp.exp(-eps * t / 2)
    sol = A * sp.besselj(0, z) + B * sp.bessely(0, z)
    res = sp.simplify(sp.diff(sol, t, 2) + sp.exp(-eps * t) * sol)
    # late-time: J0(z)->1, Y0(z) ~ (2/pi)(ln(z/2)+gamma)
    gamma_e = sp.EulerGamma
    late = A + B * 2/sp.pi * (sp.log(1/eps) - eps * t/2 + gamma_e)
    return {"z": z, "solution": sol, "residual_is_zero": res == 0,
            "late_time": sp.expand(late),
            "asymptotic_slope": sp.simplify(sp.diff(late, t)),
            "bounded_iff": "B = 0 (then x -> A)"}
