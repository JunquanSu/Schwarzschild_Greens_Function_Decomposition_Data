import RWZ.GeneralASStokesContourFarJet
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def gascFarPairW (ell:ℕ) (σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  wronskian (gascFar ell σ t (waeAS ell)) (gascFarPrime ell σ t (waeAS ell))
    (gascFar ell σ t s) (gascFarPrime ell σ t s)

theorem gasc_far_pair_atTop (ell:ℕ) (hell:2≤ell) {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (waeAS ell) (1/8:ℝ)) :
    Tendsto (gascFarPairW ell σ s) atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := gasc_far_disk_bound ell hell
  have h0 := strength_contour_decay_zero (fun t ht => (hb σ t (waeAS ell) hσ ht (by simp)).1)
  have h1 := strength_contour_decay_zero (fun t ht => (hb σ t (waeAS ell) hσ ht (by simp)).2)
  have h2 := strength_contour_decay_zero (fun t ht => (hb σ t s hσ ht hs).1)
  have h3 := strength_contour_decay_zero (fun t ht => (hb σ t s hσ ht hs).2)
  simpa [gascFarPairW,wronskian] using (h0.mul h3).sub (h2.mul h1)

/-- Ordinary two-frequency Green identity; no mixed derivative or
frequency variation equation is supplied as a premise. -/
theorem gasc_far_pair_derivative (ell:ℕ) (hell:2≤ell) {σ t : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) (hs : s ∈ closedBall (waeAS ell) (1/8:ℝ)) :
    HasDerivAt (gascFarPairW ell σ s)
      (speed bankDerivativeTilt σ*(s^2-(waeAS ell)^2)*
        (gascFar ell σ t (waeAS ell)*gascFar ell σ t s)) t := by
  have ha := bank_derivative_admissible hσ
  have hd := (gasc_disk_damping ell hell hσ hs).trans' (by norm_num : (0:ℝ)≤1/4)
  have hn := (gasc_disk_frequency ell hell hs).2.2
  have h0 := far_derivative .axial ell hell ha (wae_as_nonzero ell hell)
    (by rw [gasc_as_damping ell]; exact div_nonneg (gasc_gamma_positive ell hell).le (by norm_num)) t
  have h1 := far_derivative .axial ell hell ha hn hd t
  have hp0 := far_prime_derivative .axial ell hell ha (wae_as_nonzero ell hell)
    (by rw [gasc_as_damping ell]; exact div_nonneg (gasc_gamma_positive ell hell).le (by norm_num)) ht
  have hp1 := far_prime_derivative .axial ell hell ha hn hd ht
  convert (h0.mul hp1).sub (h1.mul hp0) using 1
  dsimp [gascFar, gascFarPrime]
  ring

theorem gasc_far_value_continuous (ell:ℕ) (hell:2≤ell) {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (waeAS ell) (1/8:ℝ)) :
    Continuous (fun t => gascFar ell σ t s) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (far_derivative .axial ell hell (bank_derivative_admissible hσ)
    (gasc_disk_frequency ell hell hs).2.2
    ((gasc_disk_damping ell hell hσ hs).trans' (by norm_num : (0:ℝ)≤1/4)) t).continuousAt

theorem gasc_product_integrable (ell:ℕ) (hell:2≤ell) {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (waeAS ell) (1/8:ℝ)) :
    IntegrableOn (fun t => gascFar ell σ t (waeAS ell)*gascFar ell σ t s) (Ioi 0) := by
  obtain ⟨K,hK,hb⟩ := gasc_far_disk_bound ell hell
  have he : (fun t:ℝ => Real.exp (-t/2)) = (fun t:ℝ => Real.exp ((-1/2)*t)) := by
    funext t; congr 1; ring
  have hi : IntegrableOn (fun t:ℝ => K^2*Real.exp (-t/2)) (Ioi 0) := by
    rw [show (fun t:ℝ => K^2*Real.exp (-t/2)) = (fun t:ℝ => K^2*Real.exp ((-1/2)*t)) by
      funext t; rw [congrFun he t]]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul _
  apply hi.mono' ((gasc_far_value_continuous ell hell hσ (by simp)).mul
    (gasc_far_value_continuous ell hell hσ hs)).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul]
  have hh := mul_le_mul (hb σ t (waeAS ell) hσ ht.le (by simp)).1
    (hb σ t s hσ ht.le hs).1 (norm_nonneg _) (by positivity : 0≤K*Real.exp (-t/4))
  have hx : Real.exp (-t/4)^2=Real.exp (-t/2) := by rw [←Real.exp_nat_mul]; congr 1; ring
  convert hh using 1
  rw [←hx]
  ring

/-- Actual improper variation identity. The endpoint term is removed
using the proved two-frequency decay, not an assumed boundary condition. -/
theorem gasc_actual_far_variation (ell:ℕ) (hell:2≤ell) {σ : ℝ} {s : ℂ}
    (hσ : σ=1 ∨ σ=-1) (hs : s ∈ closedBall (waeAS ell) (1/8:ℝ)) :
    (speed bankDerivativeTilt σ*(s^2-(waeAS ell)^2))*
      (∫ t in Ioi (0:ℝ), gascFar ell σ t (waeAS ell)*gascFar ell σ t s) =
      -gascFarPairW ell σ s 0 := by
  have hi := (gasc_product_integrable ell hell hσ hs).const_mul (speed bankDerivativeTilt σ*(s^2-(waeAS ell)^2))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => gasc_far_pair_derivative ell hell hσ ht hs) hi
    (gasc_far_pair_atTop ell hell hσ hs)
  simpa only [integral_const_mul,zero_sub] using hh

end RWZ
