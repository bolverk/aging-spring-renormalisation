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

from aging_spring import sharp_threshold as st

def test_leander_constants_and_symbolic():
    assert abs(st.J - 2.4048255577) < 1e-9
    assert abs(st.Z0 + 0.3686603744) < 1e-9
    assert abs(st.M_CONST - 1.5772156649) < 1e-9
    assert abs(st.C_STAR - 2.0474730223) < 1e-9
    r = sym.leander_layer_checks()
    assert r["layer_residual_J0_zero"] and r["layer_residual_Y0_zero"]
    assert r["b_residual_zero"] and r["logK_expansion_ok"]
    assert r["c_star_formula_ok"] and r["snap_identity_ok"]

def test_sharp_threshold_p1_exact_and_kt_gap():
    # p=1: sigma=0, prediction exact; t*_KT = T, gap = |z0| Delta
    bal = st.balance(0.05, 1.0)
    assert abs(st.t_sharp(0.05, 1.0) - st.t_sharp_predicted(0.05, 1.0)) < 1e-6
    assert abs(num.t_star_kt(0.05, 1.0) - bal["T"]) < 1e-6
    gap = (num.t_star_kt(0.05, 1.0) - st.t_sharp(0.05, 1.0))/bal["Delta"]
    assert abs(gap - abs(st.Z0)) < 1e-6

@pytest.mark.parametrize("p,eps,ts_theirs,v_theirs",
                         [(1.25, 0.05, 29.03, 0.2267), (2.0, 0.01, 13.40, 0.2296)])
def test_leander_table1_rows(p, eps, ts_theirs, v_theirs):
    assert abs(st.t_sharp(eps, p) - ts_theirs) < 0.01
    assert abs(st.velocity_exact(eps, p) - v_theirs) < 5e-4
    assert st.t_sharp(eps, p) < num.t_star_kt(eps, p)

def test_sharp_error_scaling_order():
    rows = st.error_scaling(2.0, (1e-3, 1e-5))
    # error/Delta decreases roughly like U^-2 (err*U^2 stays O(1))
    assert rows[1]["err_over_Delta"] < rows[0]["err_over_Delta"]/2
    assert all(0.5 < r["err_times_U2"] < 3.0 for r in rows)

def test_snap_large_p():
    r = st.snap_V(50, 400)
    assert r["V"] <= 1.0
    assert abs(r["V"] - r["V_snap_approx"]) < 0.002
