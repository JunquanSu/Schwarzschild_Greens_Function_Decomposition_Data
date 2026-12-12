import RWZ.SpecialFrequencyStrengthContourFarJet
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def strengthContourFarPairW (σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  wronskian (strengthContourFar σ t (-4)) (strengthContourFarPrime σ t (-4))
    (strengthContourFar σ t s) (strengthContourFarPrime σ t s)

theorem strength_contour_exp_decay : Tendsto (fun t:ℝ => Real.exp (-t/4)) atTop (𝓝 0) := by
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/4))
  convert hh using 1
  funext t
  simp only [Function.comp_apply,id_eq]
  congr 1
  ring

theorem strength_contour_decay_zero {f : ℝ → ℂ} {K : ℝ}
    (hb : ∀ t, 0≤t → ‖f t‖ ≤ K*Real.exp (-t/4)) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using strength_contour_exp_decay.const_mul K)
  exact (eventually_ge_atTop (0:ℝ)).mono (fun t ht => hb t ht)

theorem strength_contour_far_pair_atTop {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    Tendsto (strengthContourFarPairW σ s) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := strength_contour_far_disk_bound
  have h0 := strength_contour_decay_zero (fun t ht => (hb σ t (-4) hσ ht (by simp)).1)
  have h1 := strength_contour_decay_zero (fun t ht => (hb σ t (-4) hσ ht (by simp)).2)
  have h2 := strength_contour_decay_zero (fun t ht => (hb σ t s hσ ht hs).1)
  have h3 := strength_contour_decay_zero (fun t ht => (hb σ t s hσ ht hs).2)
  simpa [strengthContourFarPairW,wronskian] using (h0.mul h3).sub (h2.mul h1)

/-- Ordinary two-frequency Green identity; no mixed derivative or
frequency variation equation is supplied as a premise. -/
theorem strength_contour_far_pair_derivative {σ t : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    HasDerivAt (strengthContourFarPairW σ s)
      (speed bankDerivativeTilt σ*(s^2-16)*
        (strengthContourFar σ t (-4)*strengthContourFar σ t s)) t := by
  have ha := bank_derivative_admissible hσ
  have hd := (bank_derivative_disk_damping hσ hs).trans' (by norm_num : (0:ℝ)≤1/4)
  have hn := (strength_contour_disk_frequency hs).2.2
  have h0 := far_derivative .axial 2 (by norm_num) ha (by norm_num : (-4:ℂ)≠0)
    (by rw [bank_derivative_AS_damping]; norm_num) t
  have h1 := far_derivative .axial 2 (by norm_num) ha hn hd t
  have hp0 := far_prime_derivative .axial 2 (by norm_num) ha (by norm_num : (-4:ℂ)≠0)
    (by rw [bank_derivative_AS_damping]; norm_num) ht
  have hp1 := far_prime_derivative .axial 2 (by norm_num) ha hn hd ht
  convert (h0.mul hp1).sub (h1.mul hp0) using 1
  dsimp [strengthContourFar, strengthContourFarPrime]
  ring

theorem strength_contour_far_value_continuous {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    Continuous (fun t => strengthContourFar σ t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (far_derivative .axial 2 (by norm_num) (bank_derivative_admissible hσ)
    (strength_contour_disk_frequency hs).2.2
    ((bank_derivative_disk_damping hσ hs).trans' (by norm_num : (0:ℝ)≤1/4)) t).continuousAt

theorem strength_contour_product_integrable {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    IntegrableOn (fun t => strengthContourFar σ t (-4)*strengthContourFar σ t s) (Ioi 0) := by
  obtain ⟨K,hK,hb⟩ := strength_contour_far_disk_bound
  have he : (fun t:ℝ => Real.exp (-t/2)) = (fun t:ℝ => Real.exp ((-1/2)*t)) := by
    funext t; congr 1; ring
  have hi : IntegrableOn (fun t:ℝ => K^2*Real.exp (-t/2)) (Ioi 0) := by
    rw [show (fun t:ℝ => K^2*Real.exp (-t/2)) = (fun t:ℝ => K^2*Real.exp ((-1/2)*t)) by
      funext t; rw [congrFun he t]]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul _
  apply hi.mono' ((strength_contour_far_value_continuous hσ (by simp)).mul
    (strength_contour_far_value_continuous hσ hs)).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  have hh := mul_le_mul (hb σ t (-4) hσ ht.le (by simp)).1
    (hb σ t s hσ ht.le hs).1 (norm_nonneg _) (by positivity : 0≤K*Real.exp (-t/4))
  have hx : Real.exp (-t/4)^2=Real.exp (-t/2) := by rw [←Real.exp_nat_mul]; congr 1; ring
  convert hh using 1
  rw [←hx]
  ring

/-- Actual improper variation identity. The endpoint term is removed
using the proved two-frequency decay, not an assumed boundary condition. -/
theorem strength_contour_actual_far_variation {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (-4:ℂ) (1/8:ℝ)) :
    (speed bankDerivativeTilt σ*(s^2-16))*
      (∫ t in Ioi (0:ℝ), strengthContourFar σ t (-4)*strengthContourFar σ t s) =
      -strengthContourFarPairW σ s 0 := by
  have hi := (strength_contour_product_integrable hσ hs).const_mul (speed bankDerivativeTilt σ*(s^2-16))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => strength_contour_far_pair_derivative hσ ht hs) hi
    (strength_contour_far_pair_atTop hσ hs)
  simpa only [integral_const_mul,zero_sub] using hh

end RWZ
