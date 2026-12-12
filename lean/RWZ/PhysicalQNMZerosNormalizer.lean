import RWZ.PhysicalQNMZerosFamily
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric
open scoped Topology

/-- A quantitative clearance on the entire allowed radius 1/32. The exact
center phase is supplied by the model geometry, not by fitted roots. -/
theorem factor_clearance_near_center {c s : ℂ}
    (hc : Complex.exp (-4*(π:ℂ)*I*c)=-(1/3:ℂ))
    (hs : ‖s-c‖≤(1/32:ℝ)) :
    (1/3:ℝ)≤‖PhysicalIncidenceProjector.factor s‖ := by
  have hn : ‖-4*(π:ℂ)*I*(s-c)‖≤(1/2:ℝ) := by
    rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_neg,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    calc
      _ ≤ 4*π*(1/32) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ _ := by nlinarith [Real.pi_lt_four]
  have hb : Real.exp (1/2:ℝ)≤2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)
    norm_num at h ⊢
    exact h
  apply factor_lower_of_exp_norm
  rw [show -4*(π:ℂ)*I*s=(-4*(π:ℂ)*I*c)+(-4*(π:ℂ)*I*(s-c)) by ring,
    Complex.exp_add,hc,norm_mul]
  have he : ‖Complex.exp (-4*(π:ℂ)*I*(s-c))‖≤2 :=
    (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.mpr hn).trans hb)
  rw [show ‖-(1/3:ℂ)‖=(1/3:ℝ) by norm_num]
  nlinarith

end RWZ.PhysicalQNMZeros
