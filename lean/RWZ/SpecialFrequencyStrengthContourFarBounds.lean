import RWZ.SpecialFrequencyStrengthDerivative
import RWZ.ExteriorCollarBounds
import Mathlib.Analysis.Complex.Liouville

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

noncomputable def strengthContourPoint (σ t : ℝ) : ℂ :=
  ExteriorCollar.point 1 bankDerivativeHeight bankDerivativeTilt σ t
noncomputable def strengthContourFar (σ t : ℝ) (s : ℂ) : ℂ :=
  farJost .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t
noncomputable def strengthContourFarPrime (σ t : ℝ) (s : ℂ) : ℂ :=
  farPrime .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ s t

theorem strength_contour_disk_frequency {s : ℂ}
    (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) : 3 ≤ ‖s‖ ∧ ‖s‖ ≤ 5 ∧ s≠0 := by
  have hn : ‖s+4‖ ≤ (1/8:ℝ) := by simpa [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hu := norm_sub_le (s+4) (4:ℂ)
  have hl := norm_sub_le (s+4) s
  norm_num at hu hl
  refine ⟨by linarith,by linarith,?_⟩
  intro h; subst s; norm_num at hn

theorem strength_contour_phase {σ t : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    ‖Complex.exp (-s*strengthContourPoint σ t)‖ ≤
      Real.exp (5*(1+bankDerivativeHeight))*Real.exp (-t/4) := by
  have hB := bank_derivative_height_positive
  have hb : ‖base 1 bankDerivativeHeight σ‖ ≤ 1+bankDerivativeHeight := by
    have hh := norm_add_le (1:ℂ) ((σ*bankDerivativeHeight:ℝ)*Complex.I)
    rcases hσ with rfl|rfl <;> simpa [base,norm_mul,abs_of_pos hB] using hh
  have hp : (-s*strengthContourPoint σ t).re = (-s*base 1 bankDerivativeHeight σ).re-
      (damping s bankDerivativeTilt σ).re*t := by
    dsimp [strengthContourPoint,point,base,damping]
    push_cast
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
    ring
  have hc : (-s*base 1 bankDerivativeHeight σ).re ≤ 5*(1+bankDerivativeHeight) := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_neg]
    exact mul_le_mul (strength_contour_disk_frequency hs).2.1 hb (norm_nonneg _) (by norm_num)
  rw [Complex.norm_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hp]
  have hd := mul_le_mul_of_nonneg_right (bank_derivative_disk_damping hσ hs) ht
  linarith

/-- BOTH actual physical rows decay uniformly on the whole fixed AS disk.
No endpoint asymptotic, incidence or frequency-derivative bound is input. -/
theorem strength_contour_far_disk_bound :
    ∃ K : ℝ, 0<K ∧ ∀ (σ t : ℝ) (s : ℂ), (σ=1 ∨ σ=-1) → 0≤t →
      s ∈ closedBall (-4:ℂ) (1/8:ℝ) →
      ‖strengthContourFar σ t s‖ ≤ K*Real.exp (-t/4) ∧
      ‖strengthContourFarPrime σ t s‖ ≤ K*Real.exp (-t/4) := by
  obtain ⟨C,hC,hfar⟩ := far_state_bound .axial 2 (by norm_num)
  let M := Real.exp C*(1+C)
  let A := Real.exp (5*(1+bankDerivativeHeight))
  refine ⟨5*A*M,by dsimp [A,M]; positivity,?_⟩
  intro σ t s hσ ht hs
  have hB : 8<bankDerivativeHeight := by
    have hh := ExteriorCollar.far_height_large
    dsimp [bankDerivativeHeight]; linarith
  have hn := strength_contour_disk_frequency hs
  have hsn : 0<‖s‖ := by linarith [hn.1]
  have hd := (bank_derivative_disk_damping hσ hs).trans' (by norm_num : (0:ℝ)≤1/4)
  have hb := hfar 1 bankDerivativeHeight bankDerivativeTilt σ s t
    (bank_derivative_admissible hσ) hn.2.2 hd
  have hr : C/(‖s‖*bankDerivativeHeight) ≤ C := by
    apply (div_le_iff₀ (mul_pos hsn (by linarith : 0<bankDerivativeHeight))).mpr
    have hm : 1 ≤ ‖s‖*bankDerivativeHeight := by nlinarith [norm_nonneg s]
    nlinarith
  have he := Real.exp_le_exp.mpr hr
  have hM : Real.exp (C/(‖s‖*bankDerivativeHeight)) ≤ M :=
    he.trans (le_mul_of_one_le_right (Real.exp_pos C).le (by linarith))
  have hpM : Real.exp (C/(‖s‖*bankDerivativeHeight))*(1+C/(‖s‖*bankDerivativeHeight)) ≤ M := by
    exact mul_le_mul he (add_le_add_left hr 1) (by positivity) (Real.exp_pos C).le
  have hE := strength_contour_phase hσ ht hs
  have hE0 : 0<‖Complex.exp (-s*strengthContourPoint σ t)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  simp only [norm_div,norm_mul,norm_neg] at hb
  have hv := (div_le_iff₀ hE0).mp (hb.1.trans hM)
  have hpn : ‖-s*Complex.exp (-s*strengthContourPoint σ t)‖ =
      ‖s‖*‖Complex.exp (-s*strengthContourPoint σ t)‖ := by rw [norm_mul,norm_neg]
  change ‖strengthContourFar σ t s‖ ≤ _ at hv
  have hvp := (div_le_iff₀ (mul_pos (norm_pos_iff.mpr hn.2.2) hE0)).mp
    (show ‖strengthContourFarPrime σ t s‖/(‖s‖*‖Complex.exp (-s*strengthContourPoint σ t)‖) ≤ M by
      exact hb.2.trans hpM)
  have hv1 := hv.trans (mul_le_mul_of_nonneg_left hE (by dsimp [M]; positivity))
  have hv2 := hvp.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hn.2.1 hE hE0.le (by norm_num)) (by dsimp [M]; positivity))
  constructor
  · dsimp [A] at hv1 ⊢
    nlinarith [show 0 ≤ M*Real.exp (5*(1+bankDerivativeHeight))*Real.exp (-t/4) by dsimp [M]; positivity]
  · dsimp [A]
    nlinarith [hv2]

end RWZ
