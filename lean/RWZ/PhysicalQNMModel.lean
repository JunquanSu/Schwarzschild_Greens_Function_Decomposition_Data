import RWZ.ZeroDisk
import RWZ.HorizonFloquetPhase

namespace RWZ.PhysicalQNM
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def model (s : ℂ) : ℂ := 1+3*Complex.exp (-4*(π:ℂ)*I*s)
noncomputable def height : ℝ := Real.log 3/(4*π)
noncomputable def radius : ℝ := 1/(64*π)
noncomputable def realCenter (n : ℕ) : ℝ := (n:ℝ)/2+1/4
noncomputable def center (n : ℕ) : ℂ := -(realCenter n:ℂ)-I*(height:ℂ)

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem center_phase (n : ℕ) :
    -4*(π:ℂ)*I*center n = -(Real.log 3:ℂ)+(π:ℂ)*I+(n:ℂ)*(2*(π:ℂ)*I) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold center realCenter height
  push_cast
  field_simp [hp]
  ring_nf
  rw [I_sq]
  ring

theorem center_exp (n : ℕ) : Complex.exp (-4*(π:ℂ)*I*center n) = -(1/3:ℂ) := by
  have hr : Complex.exp (-(Real.log 3:ℂ)) = (1/3:ℂ) := by
    rw [Complex.exp_neg,←Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<3)]
    norm_num
  rw [center_phase,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I,hr]
  ring

theorem model_center (n : ℕ) : model (center n) = 0 := by
  rw [model,center_exp]
  norm_num

theorem model_hasDerivAt (s : ℂ) :
    HasDerivAt model (-12*(π:ℂ)*I*Complex.exp (-4*(π:ℂ)*I*s)) s := by
  have hd := (((Complex.hasDerivAt_exp _).comp s
    ((hasDerivAt_id s).const_mul (-4*(π:ℂ)*I))).const_mul 3).const_add 1
  convert hd using 1
  dsimp [model]
  ring

theorem model_center_derivative (n : ℕ) : deriv model (center n) = 4*(π:ℂ)*I := by
  rw [(model_hasDerivAt _).deriv,center_exp]
  ring

theorem model_translate (n : ℕ) (s : ℂ) :
    model s = 1-Complex.exp (-4*(π:ℂ)*I*(s-center n)) := by
  have he : -4*(π:ℂ)*I*s = -4*(π:ℂ)*I*center n+(-4*(π:ℂ)*I*(s-center n)) := by ring
  unfold model
  rw [he,Complex.exp_add,center_exp]
  ring

theorem model_derivative_translate (n : ℕ) (s : ℂ) :
    deriv model s = (4*(π:ℂ)*I)*Complex.exp (-4*(π:ℂ)*I*(s-center n)) := by
  have he : -4*(π:ℂ)*I*s = -4*(π:ℂ)*I*center n+(-4*(π:ℂ)*I*(s-center n)) := by ring
  rw [(model_hasDerivAt s).deriv,he,Complex.exp_add,center_exp]
  ring

theorem model_derivative_norm : ‖4*(π:ℂ)*I‖ = 4*π := by
  rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num

theorem model_derivative_disk (n : ℕ) (s : ℂ) (hs : s ∈ closedBall (center n) radius) :
    ‖deriv model s-4*(π:ℂ)*I‖ ≤ ‖4*(π:ℂ)*I‖/8 := by
  have hd : ‖s-center n‖ ≤ radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  have hz : ‖-4*(π:ℂ)*I*(s-center n)‖ ≤ (1/16:ℝ) := by
    rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_neg,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    calc
      _ ≤ 4*π*radius := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by unfold radius; field_simp; ring
  have he := Complex.norm_exp_sub_one_le (hz.trans (by norm_num : (1/16:ℝ)≤1))
  rw [model_derivative_translate,show (4*(π:ℂ)*I)*Complex.exp (-4*(π:ℂ)*I*(s-center n))-
    4*(π:ℂ)*I = (4*(π:ℂ)*I)*(Complex.exp (-4*(π:ℂ)*I*(s-center n))-1) by ring,norm_mul]
  calc
    _ ≤ ‖4*(π:ℂ)*I‖*(2*‖-4*(π:ℂ)*I*(s-center n)‖) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ ‖4*(π:ℂ)*I‖*(2*(1/16)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

/-- Exact physical Floquet convention used by the actual N1 consumer. -/
theorem model_floquet (s : ℂ) : model s = 1+3*((horizonFloquetMultiplier s)⁻¹)^2 := by
  unfold model horizonFloquetMultiplier
  rw [←Complex.exp_neg,←Complex.exp_nat_mul]
  congr 2
  ring

end RWZ.PhysicalQNM
