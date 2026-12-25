import numpy as np
from aging_spring import numerics as num
from aging_spring import symbolic_checks as sym

def test_total_phase_p1():
    assert abs(num.total_phase(0.05, 1.0) - 2/0.05) < 1e-12

def test_mu_phase_identity_p1():
    for t in (1.0, 10.0, 50.0):
        assert abs(num.mu(t, 0.05, 1.0) * num.remaining_phase(t, 0.05, 1.0) - 1) < 1e-10

def test_symbolic_checks():
    assert sym.naive_expansion(1)["check"]
    assert sym.bessel_p1()["residual_is_zero"]

def test_finite_zeros_scaling():
    z = num.zeros_and_slope(0.1, 1.0)
    assert abs(z["n_zeros"] - num.total_phase(0.1, 1.0)/np.pi) <= 1.5
