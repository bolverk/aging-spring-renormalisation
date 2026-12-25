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

from aging_spring import remaining_phase as rp

def test_remaining_phase_symbolic():
    r = sym.remaining_phase_checks()
    assert r["layer_residual_zero"] and r["z_ode_ok"] and r["z0_identity_ok"]

def test_delta_convention_reconciliation_p1_exact():
    # Delta_z = 2 Delta_L exactly at p=1; KT gap 0.18433 vs 0.36866
    c = rp.centre(0.05, 1.0)
    assert abs(c["Delta_ratio"] - 2.0) < 1e-9
    assert abs(c["t_sharp_pred"] - st.t_sharp(0.05, 1.0)) < 1e-6
    gap_z = (num.t_star_kt(0.05, 1.0) - st.t_sharp(0.05, 1.0))/c["Delta_z"]
    assert abs(gap_z - abs(st.Z0)/2) < 1e-9
    assert abs(abs(st.Z0)/2 - 0.18433) < 1e-5

def test_remaining_phase_table_eps005():
    rows = {r["p"]: r for r in rp.table_eps005()}
    assert rows[0.5]["N"] == 1019 and rows[1.0]["N"] == 13
    assert rows[1.25]["N"] == 6 and rows[2.0]["N"] == 2
    assert abs(rows[1.25]["v"] - 0.2267213140) < 1e-9  # KT Fig.3 value
    assert abs(rows[2.0]["t_sharp"] - 3.81494) < 1e-4
    # Delta ratio -> 2 from below/above, KT gap_z -> 0.18433
    assert 1.7 < rows[2.0]["Delta_ratio"] < 2.2

def test_remaining_phase_error_order():
    rows = rp.error_scaling_z(2.0, (1e-2, 1e-4))
    assert rows[1]["err_over_Delta_z"] < rows[0]["err_over_Delta_z"]
    assert all(0.1 < abs(r["err_times_L"]) < 0.5 for r in rows)
    assert rows[1]["kt_gap_over_Delta_z"] > rows[0]["kt_gap_over_Delta_z"]

def test_zero_count_not_ceil_phase():
    # exact Pruefer count; ceil(Phi_inf/pi) fails at moderate eps
    r = rp.prufer_zero_count(0.2, 1.0)
    assert r["N_prufer"] == 3 and r["ceil_Phi_over_pi"] == 4

def test_bounded_spacing_tends_to_pi_not_equal():
    roots = rp.bounded_spacing(1.25, eps_lo=0.04, eps_hi=0.25, n_scan=30)
    spacings = [r["spacing"] for r in roots if "spacing" in r]
    assert spacings and all(s > np.pi for s in spacings)  # p=1.25: above pi
    assert spacings[0] > spacings[-1] > np.pi  # decreasing toward pi

from aging_spring import long_papers as lp

def test_long_c_constant_and_symbolic():
    assert abs(lp.C_LONG - 0.1867155315) < 1e-9
    assert abs(lp.C_LONG - lp.c_long_integral()) < 1e-10
    r = sym.long_paper_checks()
    assert r["model_residuals_zero"] and r["ell_ok"]

def test_long_paper1_prediction():
    rows = {(r["p"], r["eps"]): r for r in lp.paper1_table(
        cases=((1.25, 0.05), (2.0, 0.01)))}
    for r in rows.values():
        assert abs(r["mu_T"] - 1.0) < 1e-9
        assert abs(r["err_r2_over_L"]) < 0.1
        # sharper than Leander prediction at these cases
        assert abs(r["tau_exact"]-r["tau_pred_long"]) < abs(
            r["tau_exact"]-r["tau_pred_leander"])

def test_long_paper2_density():
    assert abs(lp.last_zero_cdf(0) - 0.4634480404) < 1e-8
    assert abs(lp.last_zero_cdf(100) - 0.9950061996) < 1e-8
    assert abs(lp.reversal_eps_probability(0.01) - 3.34e-5) < 1e-6

def test_long_papers34_examples():
    d = lp.diagonal_system_check()
    assert abs(d["b_tau"]) < 1e-10
    assert d["singular_values"][0] == d["singular_values"][1] > 0
    r = lp.rotating_example()
    assert r["diag"] == [2.0, 8.0] and abs(r["det"]-7) < 1e-12
    assert lp.constant_matrix_connection()["max_resid"] < 1e-10
