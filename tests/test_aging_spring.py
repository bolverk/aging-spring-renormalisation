import numpy as np
import pytest
from scipy.integrate import quad
from aging_spring import numerics as num
from aging_spring import symbolic_checks as sym

def test_total_phase_p1():
    assert abs(num.total_phase(0.05, 1.0) - 2/0.05) < 1e-12

def test_mu_phase_identity_p1():
    for t in (1.0, 10.0, 50.0):
        assert abs(num.mu(t, 0.05, 1.0) * num.remaining_phase(t, 0.05, 1.0) - 1) < 1e-10

def test_symbolic_checks():
    assert sym.naive_expansion(1)["check"]
    assert sym.naive_expansion(2)["check"]
    assert sym.bessel_p1()["residual_is_zero"]
    assert sym.secular_growth()["residual_is_lower_order"]
    rg = sym.rg_derivation()
    assert rg["absorption_identity_holds"]
    w = sym.wkb_ansatz_residual()
    assert w["residual_per_x_equals_minus_Q"]
    # dimensionless residual = -Q/omega^2, not Q
    import sympy as sp
    assert sp.simplify(w["dimensionless_residual"] + w["Q"]/w["omega"]**2) == 0
    chk = sym.wkb_first_order_check()
    assert sp.simplify(chk["p1_difference"] + sp.sin(sym.t)/4) == 0

@pytest.mark.parametrize("p", [0.5, 1.0, 2.0])
def test_t_star_integral_condition(p):
    eps = 0.05
    ts = num.t_star(eps, p)
    assert abs(num.kt_integral(ts, eps, p) - 1.0) < 1e-8
    # exact closed form vs direct quadrature of the defining integral
    val, _ = quad(lambda eta: np.exp(-eps*eta**p)*(eta-ts), ts, np.inf,
                  limit=200)
    assert abs(val - 1.0) < 1e-4  # quad itself is inaccurate at t~1e5
    # t_star precedes t_mu1; mu(t_star) ~ 1/2 (exact for p=1)
    assert ts < num.t_mu1(eps, p)
    assert 0.3 < num.mu(ts, eps, p) < 0.6
    if p == 1.0:
        assert abs(num.mu(ts, eps, p) - 0.5) < 1e-9
        assert abs(ts - 119.82929094215919) < 1e-6
        assert abs(num.t_mu1(eps, p) - 147.55517816455745) < 1e-6

def test_mu_crossings_p_less_1():
    roots = num.mu_crossings(0.05, 0.5)
    assert len(roots) == 2          # initial layer + late freeze-out
    assert num.t_mu1(0.05, 0.5) == roots[-1]
    assert len(num.mu_crossings(0.05, 2.0)) == 1

@pytest.mark.parametrize("p,eps", [(0.5, 0.3), (2.0, 0.03)])
def test_finite_zeros_scaling_general_p(p, eps):
    z = num.zeros_and_slope(eps, p)
    assert abs(z["n_zeros"] - num.total_phase(eps, p)/np.pi) <= 2.0

def test_finite_zeros_scaling():
    z = num.zeros_and_slope(0.1, 1.0)
    assert abs(z["n_zeros"] - num.total_phase(0.1, 1.0)/np.pi) <= 1.5

def test_wkb_envelope_guard():
    r = num.wkb_envelope_error(0.01, 2.0)
    if r["n_extrema"] < 3:
        assert np.isnan(r["max_rel_err"])
    r1 = num.wkb_envelope_error(0.05, 1.0)
    assert r1["n_extrema"] >= 3 and r1["max_rel_err"] < 0.01

def test_bounded_solution_convergence():
    r = num.bounded_solution(0.05, 1.0)
    assert abs(r["slope_check"]) < 1e-6
    assert r["b_drift"] < 1e-3  # finite-horizon slope, drift reported
