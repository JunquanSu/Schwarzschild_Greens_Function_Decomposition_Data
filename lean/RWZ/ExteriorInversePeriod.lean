import RWZ.ExteriorInversePoisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace RWZ
open Real Complex Set Metric Filter MeasureTheory
open scoped Topology

noncomputable def exteriorPoissonMajorant (h t : ℝ) : ℝ :=
  (‖1+Complex.exp ((h:ℂ)+(t:ℂ)*Complex.I)‖^2)⁻¹

theorem exterior_circle_norm_formula (r t : ℝ) :
    ‖1+circleMap 0 r t‖^2 = 1+2*r*Real.cos t+r^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [circleMap,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.exp_re,Complex.exp_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,
    Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero,sub_zero,Real.exp_zero]
  linear_combination r^2*(Real.sin_sq_add_cos_sq t)

theorem exterior_exp_circle (h t : ℝ) :
    Complex.exp ((h:ℂ)+(t:ℂ)*Complex.I) = circleMap 0 (Real.exp h) t := by
  rw [Complex.exp_add,circleMap]
  simp only [zero_add,Complex.ofReal_exp]

theorem exterior_exp_norm_factor (h t : ℝ) :
    ‖1+Complex.exp ((h:ℂ)+(t:ℂ)*Complex.I)‖^2 =
      (Real.exp h)^2*‖1+circleMap 0 (Real.exp (-h)) t‖^2 := by
  rw [exterior_exp_circle,exterior_circle_norm_formula,exterior_circle_norm_formula,Real.exp_neg]
  field_simp
  ring

theorem exterior_majorant_disk (h t : ℝ) :
    exteriorPoissonMajorant h t = (Real.exp (-h))^2*(‖1+circleMap 0 (Real.exp (-h)) t‖^2)⁻¹ := by
  rw [exteriorPoissonMajorant,exterior_exp_norm_factor,mul_inv_rev,Real.exp_neg]
  simp only [inv_pow]
  ring

theorem exterior_majorant_continuous {h : ℝ} (hh : 0 < h) : Continuous (exteriorPoissonMajorant h) := by
  apply Continuous.inv₀ (by fun_prop)
  intro t
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (exterior_exp_one_add_ne_zero (by simpa using hh)))

theorem exterior_majorant_period_exact {h : ℝ} (hh : 0 < h) :
    (∫ t in (0:ℝ)..2*Real.pi, exteriorPoissonMajorant h t) =
      2*Real.pi/((Real.exp h)^2-1) := by
  have hr : 0 < Real.exp (-h) := Real.exp_pos _
  have hr1 : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
  have hden : (Real.exp h)^2-1 ≠ 0 := by nlinarith
  have hsmall : 1-(Real.exp (-h))^2 ≠ 0 := by nlinarith
  simp only [exterior_majorant_disk]
  rw [intervalIntegral.integral_const_mul,exterior_poisson_period hr hr1]
  rw [Real.exp_neg] at hsmall ⊢
  field_simp

theorem exterior_majorant_period_bound {h : ℝ} (hh : 0 < h) :
    (∫ t in (0:ℝ)..2*Real.pi, exteriorPoissonMajorant h t) ≤ Real.pi/h := by
  rw [exterior_majorant_period_exact hh]
  have he : Real.exp (2*h) = (Real.exp h)^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  have hb : 2*h ≤ (Real.exp h)^2-1 := by
    have ht := Real.add_one_le_exp (2*h)
    rw [he] at ht
    linarith
  calc
    _ ≤ 2*Real.pi/(2*h) := div_le_div_of_nonneg_left (by positivity) (by positivity) hb
    _ = _ := by field_simp; ring

theorem exterior_majorant_periodic (h : ℝ) : Function.Periodic (exteriorPoissonMajorant h) (2*Real.pi) := by
  intro t
  unfold exteriorPoissonMajorant
  have he : (h:ℂ)+((t+2*Real.pi:ℝ):ℂ)*Complex.I =
      ((h:ℂ)+(t:ℂ)*Complex.I)+(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_periodic]

theorem exterior_majorant_even (h t : ℝ) : exteriorPoissonMajorant h (-t) = exteriorPoissonMajorant h t := by
  rw [exterior_majorant_disk,exterior_majorant_disk,exterior_circle_norm_formula,
    exterior_circle_norm_formula,Real.cos_neg]

theorem exterior_majorant_nonneg (h t : ℝ) : 0 ≤ exteriorPoissonMajorant h t := by
  unfold exteriorPoissonMajorant
  positivity

/-- A finite vertical interval is controlled by finitely many periods of
the explicit majorant. The actual exterior potential is not periodic. -/
theorem exterior_majorant_finite_interval {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h →
      (∫ t in (0:ℝ)..B, exteriorPoissonMajorant h t) ≤ K/h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/(2*Real.pi))
  let N := n+1
  have hN : 0 < N := by dsimp [N]; omega
  have hBN : B ≤ (N:ℝ)*(2*Real.pi) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
    have hnN : (n:ℝ) < (N:ℝ) := by dsimp [N]; norm_num
    nlinarith [Real.pi_pos]
  refine ⟨(N:ℝ)*Real.pi,mul_pos (by exact_mod_cast hN) Real.pi_pos,?_⟩
  intro h hh
  have hc := exterior_majorant_continuous hh
  have hmult := (exterior_majorant_periodic h).intervalIntegral_add_zsmul_eq (N:ℤ) 0
    (fun a b => hc.intervalIntegrable a b)
  have hint : (∫ t in (0:ℝ)..((N:ℝ)*(2*Real.pi)), exteriorPoissonMajorant h t) =
      (N:ℝ)*(∫ t in (0:ℝ)..2*Real.pi, exteriorPoissonMajorant h t) := by
    simpa only [zero_add,zsmul_eq_mul,Int.cast_natCast] using hmult
  calc
    _ ≤ ∫ t in (0:ℝ)..((N:ℝ)*(2*Real.pi)), exteriorPoissonMajorant h t := by
      apply intervalIntegral.integral_mono_interval le_rfl hB hBN
        (Filter.Eventually.of_forall (fun t => exterior_majorant_nonneg h t))
        (hc.intervalIntegrable _ _)
    _ = _ := hint
    _ ≤ (N:ℝ)*(Real.pi/h) := mul_le_mul_of_nonneg_left (exterior_majorant_period_bound hh) (Nat.cast_nonneg _)
    _ = _ := by ring

end RWZ
