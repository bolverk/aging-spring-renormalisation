"""SymPy-verified symbolic steps for the aging-spring analysis.

Every function returns a dict of SymPy expressions / booleans so the
notebook can display the checks rather than merely assert them.
"""
import sympy as sp

t, tau, eps, p, A, phi = sp.symbols("t tau epsilon p A phi", positive=True)
x = sp.Function("x")


def naive_expansion(p_value):
    """Naive perturbation in eps for a concrete p (1 or 2).

    x = x0 + eps*x1 + ..., x0 = cos t (IC x(0)=1, x'(0)=0).
    Returns x0 and the FULL x1 (secular + amplitude + non-secular
    pieces), with an ODE-residual check.
    """
    x0 = sp.cos(t)
    rhs = t**p_value * sp.cos(t)
    y = sp.Function("y")
    x1 = sp.dsolve(sp.Eq(y(t).diff(t, 2) + y(t), rhs), y(t),
                   ics={y(0): 0, y(t).diff(t).subs(t, 0): 0}).rhs
    x1 = sp.simplify(sp.expand_trig(x1))
    return {"p": p_value, "x0": x0, "x1": x1,
            "check": sp.simplify(x1.diff(t, 2) + x1 - rhs) == 0}


def secular_growth():
    """General-p leading resonant (secular) part of x1.

    x1''+x1 = t^p cos t. Variation of parameters:
        x1 = sin t * int_0^t s^p cos^2 s ds - cos t * int_0^t s^p sin s cos s ds
    Averaging cos^2 -> 1/2, sin cos -> 0 gives the leading resonant
    part (1/2) sin t int_0^t s^p ds = t^(p+1) sin t/(2(p+1)), plus the
    amplitude piece t^p cos t/4 (see wkb_first_order_check).
    The secular term ALONE does not solve the x1 equation:
        (d^2/dt^2+1)[t^(p+1) sin t/(2(p+1))] = t^p cos t + (p/2) t^(p-1) sin t,
    i.e. the residual is lower order by t^-2 relative to the forcing
    envelope -- which is the precise sense in which it is the leading
    resonant part. Both statements are verified below.
    """
    s = sp.symbols("s", positive=True)
    integral = sp.integrate(s**p, (s, 0, t))
    secular = sp.Rational(1, 2) * integral * sp.sin(t)
    residual = sp.simplify(secular.diff(t, 2) + secular - t**p * sp.cos(t))
    return {"integral_t_p": integral, "secular_term": sp.simplify(secular),
            "residual_of_secular_alone": residual,
            "residual_is_lower_order": sp.simplify(
                residual / (t**p)) == p * sp.sin(t) / (2 * t),
            "breakdown_time": eps**(-1/(p+1))}


def rg_derivation():
    """Goldenfeld renormalisation, done explicitly at O(eps).

    Naive solution with bare amplitude A and phase phi (theta = t+phi),
    keeping the amplitude and secular pieces of x1:
        x = A cos(theta) + eps*A*[ t^p/4 cos(theta)
                                   + t^(p+1)/(2(p+1)) sin(theta) ] + ...
    Re-expand t^p and t^(p+1) about an arbitrary renormalisation
    point tau. The tau-only pieces are absorbed into renormalised
        A(tau)   = A [1 + eps tau^p/4],
        phi(tau) = phi - eps tau^(p+1)/(2(p+1)),
    leaving a remainder proportional to (t-tau):
        x = A(tau) cos(t+phi(tau))
            + eps*A*(t-tau)*[ p tau^(p-1)/4 cos(theta)
                              + tau^p/2 sin(theta) ] + O(eps^2, eps(t-tau)^2).
    The RG condition d x/d tau = 0 at t=tau then gives the flow
        A'(tau)/A(tau) = eps p tau^(p-1)/4,   phi'(tau) = -eps tau^p/2.
    Integrating: A(tau) = A0 exp(eps tau^p/4) -- exactly the WKB
    amplitude factor -- while phi(tau) = phi0 - eps tau^(p+1)/(2(p+1))
    is only the O(eps) truncation of the WKB phase Phi(t)-t
    (Phi' = omega resums all orders; see wkb_first_order_check).
    Setting tau=t gives the RG-improved solution.

    Symbolic verification: cos(theta), sin(theta) are treated as
    independent symbols C, S and every identity is checked as a
    polynomial identity in them (exact, no simplification heuristics).
    """
    C, S = sp.symbols("C S")  # cos(theta), sin(theta), theta = t+phi
    # naive, amplitude + secular pieces
    x_naive = A*C + eps*A*(t**p/4*C + t**(p+1)/(2*(p+1))*S)
    # re-expand powers about tau to first order in (t-tau)
    def about(expr):
        return sp.expand(expr.subs(t, tau) + (t-tau)*sp.diff(expr, t).subs(t, tau))
    x_expanded = A*C + eps*A*(about(t**p)/4*C
                              + about(t**(p+1))/(2*(p+1))*S)
    # renormalised A(tau), phi(tau): A(tau)cos(t+phi(tau)) to O(eps)
    #   = A[1+eps tau^p/4] C + A eps tau^(p+1)/(2(p+1)) S
    A_tau = A*(1 + eps*tau**p/4)
    phi_tau = phi - eps*tau**(p+1)/(2*(p+1))
    x_renorm = A*C + eps*A*(tau**p/4*C + tau**(p+1)/(2*(p+1))*S)
    remainder = eps*A*(t-tau)*(p*tau**(p-1)/4*C + tau**p/2*S)
    absorption_ok = sp.simplify(x_expanded - x_renorm - remainder) == 0
    # RG condition: d/dtau [x_renorm + remainder] at t=tau, with A, phi
    # now functions of tau. Coefficients of C and S must vanish:
    #   C: A'(tau) - eps*A*p*tau^(p-1)/4 = 0
    #   S: -A(tau)*phi'(tau) - eps*A*tau^p/2 = 0   (to O(eps), A(tau)~A)
    dA = sp.diff(A_tau, tau)  # bare A constant: this is the O(eps) flow
    flow_A = sp.simplify(dA / A)                    # eps p tau^(p-1)/4
    flow_phi = sp.simplify(sp.diff(phi_tau, tau))   # -eps tau^p/2
    # integrate flows
    A0, phi0 = sp.symbols("A_0 phi_0")
    A_sol = A0 * sp.exp(sp.integrate(flow_A, (tau, 0, tau)))
    phi_sol = phi0 + sp.integrate(flow_phi, (tau, 0, tau))
    return {"A_tau_O_eps": A_tau, "phi_tau_O_eps": phi_tau,
            "remainder_t_minus_tau": remainder,
            "absorption_identity_holds": bool(absorption_ok),
            "flow_dlnA_dtau": flow_A, "flow_dphi_dtau": flow_phi,
            "A_integrated": sp.simplify(A_sol),
            "phi_integrated": sp.simplify(phi_sol),
            "note": "amplitude = WKB factor exactly; phase = O(eps) "
                    "truncation of Phi(t)-t"}


def wkb_first_order_check():
    """O(eps) expansion of WKB ansatz A0 exp(eps t^p/4) cos(Phi(t)),
    Phi(t)=int_0^t exp(-eps s^p/2)ds = t - eps t^(p+1)/(2(p+1))+O(eps^2),
    reproduces BOTH x1 pieces: amplitude t^p/4 cos t and secular
    t^(p+1)/(2(p+1)) sin t. Compared against exact x1 for p=1,2:
    difference is non-secular/lower order (-sin t/4 for p=1,
    -t sin t/4 for p=2), i.e. initial-condition dressing.
    """
    out = {}
    for pv in (1, 2):
        amp = sp.series(sp.exp(eps*t**pv/4), eps, 0, 2).removeO()
        phase = t - eps*t**(pv+1)/(2*(pv+1))
        # cos(phase) to O(eps): cos t + eps t^(p+1)/(2(p+1)) sin t
        wkb = sp.expand(amp*(sp.cos(t) + eps*t**(pv+1)/(2*(pv+1))*sp.sin(t)))
        wkb = sp.expand(wkb.coeff(eps, 0) + eps*wkb.coeff(eps, 1))
        x1_exact = naive_expansion(pv)["x1"]
        out[f"p{pv}_wkb_O_eps"] = wkb
        out[f"p{pv}_x1_exact"] = x1_exact
        out[f"p{pv}_difference"] = sp.simplify(
            x1_exact - wkb.coeff(eps, 1))
    return out


def wkb_ansatz_residual():
    """Plug WKB ansatz x = omega^-1/2 cos(Phi), Phi'=omega, into the ODE.

    (x''+omega^2 x)/x = -Q with
        Q = omega''/(2 omega) - 3 omega'^2/(4 omega^2).
    The dimensionless residual relative to omega^2 x is -Q/omega^2;
    Q itself carries units of omega^2 and is NOT a relative error.
    Both are returned, labelled.
    """
    om = sp.exp(-eps * t**p / 2)
    Phi = sp.Function("Phi")(t)
    ansatz = om**sp.Rational(-1, 2) * sp.cos(Phi)
    res = sp.diff(ansatz, t, 2) + om**2 * ansatz
    res = res.subs({sp.diff(Phi, t, 2): sp.diff(om, t),
                    sp.diff(Phi, t): om})
    res_per_x = sp.simplify(res / ansatz)          # = -Q
    Q = sp.simplify(sp.diff(om, t, 2)/(2*om)
                    - 3*sp.diff(om, t)**2/(4*om**2))
    return {"omega": om, "Q": Q,
            "residual_per_x_equals_minus_Q": sp.simplify(res_per_x + Q) == 0,
            "dimensionless_residual": sp.simplify(-Q / om**2),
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
    gamma_e = sp.EulerGamma
    late = A + B * 2/sp.pi * (sp.log(1/eps) - eps * t/2 + gamma_e)
    return {"z": z, "solution": sol, "residual_is_zero": res == 0,
            "late_time": sp.expand(late),
            "asymptotic_slope": sp.simplify(sp.diff(late, t)),
            "bounded_iff": "B = 0 (then x -> A)"}


def leander_layer_checks():
    """SymPy checks of Leander's Bessel inner layer (attribution:
    coreyman317/aging-spring; see sharp_threshold.py docstring).

    Limiting layer equation x_zz + e^-z x = 0, s = 2 e^(-z/2):
    solutions J0(s), Y0(s). First correction b(z) solves
    b_zz + e^-z b = (1/2) z^2 e^-z J0(s), b,b_z -> 0 at infinity.
    Also: K(z) expansion, c* from b(z0)/J0'(z0) using the Wronskian
    value Y0(j)=2/(pi j J1(j)), and the snap identity derivative
    (B'^2 + k B^2)' = k' B^2 underlying V^2 = E[B(tau)^2]."""
    z, U, sig = sp.symbols("z U sigma", real=True)
    s = 2*sp.exp(-z/2)
    J0, Y0 = sp.besselj(0, s), sp.bessely(0, s)
    res_J = sp.simplify(sp.diff(J0, z, 2) + sp.exp(-z)*J0)
    res_Y = sp.simplify(sp.diff(Y0, z, 2) + sp.exp(-z)*Y0)
    gam = sp.EulerGamma
    b = ((gam - z/2)*J0 - sp.pi/2*Y0
         + (z**2 + 4*z + 8)/4 * s*sp.besselj(1, s))
    res_b = sp.simplify(sp.diff(b, z, 2) + sp.exp(-z)*b
                        - sp.Rational(1, 2)*z**2*sp.exp(-z)*J0)
    # K(z) = exp{-U[(1+z/(pU))^p - 1]}, sigma=(1-1/p)/U:
    # log K = -z - sigma z^2/2 + O(U^-2) for bounded z.
    pp = sp.symbols("p", positive=True)
    logK = -U*((1 + z/(pp*U))**pp - 1)
    logK_series = sp.series(logK, U, sp.oo, 2).removeO()
    logK_expected = -z - (1 - 1/pp)*z**2/(2*U)
    # c*: b(z0)/(dJ0/dz at z0), dJ0/dz = (s/2) J1(s) = (j/2) J1(j),
    # J0(j)=0, Y0(j)=2/(pi j J1(j)) (Wronskian).
    j, J1j = sp.symbols("j J1j", positive=True)
    z0 = -2*sp.log(j/2)
    b_z0 = (gam - z0/2)*0 - sp.pi/2*(2/(sp.pi*j*J1j)) \
        + (z0**2 + 4*z0 + 8)/4 * j*J1j
    c_star = sp.simplify(b_z0/((j/2)*J1j))
    c_star_expected = (z0**2 + 4*z0 + 8)/2 - 2/(j**2*J1j**2)
    # Snap identity: (B'^2 + k B^2)' = k' B^2 given B'' = -k B.
    B = sp.Function("B"); k = sp.Function("k")
    energy_deriv = sp.diff(B(z).diff(z)**2 + k(z)*B(z)**2, z)
    energy_deriv = sp.simplify(
        energy_deriv.subs(B(z).diff(z, 2), -k(z)*B(z)))
    return {
        "layer_residual_J0_zero": res_J == 0,
        "layer_residual_Y0_zero": res_Y == 0,
        "b_residual_zero": res_b == 0,
        "logK_series": logK_series,
        "logK_expansion_ok": sp.simplify(logK_series - logK_expected) == 0,
        "c_star": c_star,
        "c_star_formula_ok": sp.simplify(c_star - c_star_expected) == 0,
        "energy_deriv": energy_deriv,
        "snap_identity_ok": sp.simplify(
            energy_deriv - sp.diff(k(z), z)*B(z)**2) == 0,
    }


def remaining_phase_checks():
    """SymPy checks of the remaining-phase (ChatGPT/Grok) formulation;
    attribution in remaining_phase.py docstring.

    (i) Universal layer X_ss+e^{-2s}X=0 has solution J0(e^{-s})
    (zero at s=-ln(j01)); (ii) exact ODE in z=remaining phase:
    X_zz+mu X_z+X=0 with mu=|omega'|/omega^2 (so z is not an exact
    oscillator coordinate at finite eps); (iii) z0=-2ln(j/2) identity
    linking Leander/KT-gap constants: |z0|/2=ln(j)-ln(2)... sign-checked
    numerically in tests; here the algebra z0=2ln2-2ln(j)."""
    s = sp.symbols("s", real=True)
    X = sp.besselj(0, sp.exp(-s))
    res_layer = sp.simplify(sp.diff(X, s, 2) + sp.exp(-2*s)*X)
    # z-transform: dz/dt=-omega, x(t)=X(z(t))
    t, eps, pp = sp.symbols("t eps p", positive=True)
    omega = sp.exp(-eps*t**pp/2)
    Xf = sp.Function("X"); zf = sp.Function("z")
    x = Xf(zf(t))
    # substitute z'=-omega, z''=-omega' into x''+omega^2 x, divide omega^2
    expr = sp.diff(x, t, 2) + omega**2*x
    expr = expr.subs({sp.diff(zf(t), t): -omega,
                      sp.diff(zf(t), t, 2): -sp.diff(omega, t)})
    expr = sp.simplify(expr/omega**2)
    mu = eps*pp*t**(pp-1)/2*sp.exp(eps*t**pp/2)
    expected = (sp.diff(Xf(zf(t)), zf(t), 2)
                + mu*sp.diff(Xf(zf(t)), zf(t)) + Xf(zf(t)))
    j = sp.symbols("j", positive=True)
    return {
        "layer_solution": "J0(exp(-s))",
        "layer_residual_zero": res_layer == 0,
        "z_ode": expr,
        "z_ode_ok": sp.simplify(expr - expected) == 0,
        "z0_identity_ok": sp.simplify(-2*sp.log(j/2)
                                      - (2*sp.log(2) - 2*sp.log(j))) == 0,
    }


def long_paper_checks():
    """SymPy checks for Long Papers I/IV (attribution in long_papers.py).

    (i) Varying-order model: B*(s)=G(nu) sqrt(w) J_nu(z*),
    w=1+delta s, z*=w^(-a/delta)/a, a=1-delta, nu=delta/(2a)
    solves X_ss+(1+delta s)^(-2/delta) X=0 for generic delta
    (checked at delta=1/4,-1/5 symbolically in s).
    (ii) Fixed profiles h_delta(s)=(1+delta s)^(-1/delta):
    ell_h=-h/h'=1+delta s.
    (iii) C closed form vs integral is numeric (long_papers)."""
    s = sp.symbols("s", positive=True)
    out = {}
    for delta in (sp.Rational(1, 4), sp.Rational(-1, 5)):
        a = 1 - delta
        nu = delta/(2*a)
        w = 1 + delta*s
        z = w**(-a/delta)/a
        G = sp.gamma(1+nu)*(2*a)**nu
        B = G*sp.sqrt(w)*sp.besselj(nu, z)
        res = sp.simplify(sp.diff(B, s, 2) + w**(-2/delta)*B)
        out[f"model_residual_delta_{delta}"] = res
        h = w**(-1/delta)
        ell = sp.simplify(-h/sp.diff(h, s))
        out[f"ell_delta_{delta}"] = ell
    out["model_residuals_zero"] = all(
        out[k] == 0 for k in out if k.startswith("model_residual"))
    out["ell_ok"] = (sp.simplify(out["ell_delta_1/4"]-(1+s/4)) == 0
                     and sp.simplify(out["ell_delta_-1/5"]-(1-s/5)) == 0)
    return out
