import RWZ.ExteriorInversePhysical
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ
open Complex Set Metric Filter MeasureTheory
open scoped Topology

/-- The real part may become negative on the FAR tilted ray. This is
intentional: its inverse is supplied by the actual analytic far sector. -/
noncomputable def exteriorRayPoint (h η σ t : ℝ) : ℂ := (h+η*t:ℝ)+(σ*t:ℝ)*Complex.I

theorem exterior_ray_im (h η σ t : ℝ) : (exteriorRayPoint h η σ t).im = σ*t := by
  simp [exteriorRayPoint]

theorem exterior_ray_re (h η σ t : ℝ) : (exteriorRayPoint h η σ t).re = h+η*t := by
  simp [exteriorRayPoint]

theorem exterior_ray_abs_im (h η : ℝ) {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) :
    |(exteriorRayPoint h η σ t).im| = t := by
  rcases hσ with rfl|rfl <;> simp [exterior_ray_im,abs_of_nonneg ht]

theorem exterior_ray_far_domain :
    ∃ B : ℝ, 8 < B ∧ ∀ h η σ t : ℝ, |h| ≤ 1 → |η| ≤ 1/4 →
      (σ = 1 ∨ σ = -1) → B < t → exteriorRayPoint h η σ t ∈ exteriorFarDomain := by
  obtain ⟨B,hB,hcone⟩ := exterior_far_vertical_cone
  refine ⟨B,hB,?_⟩
  intro h η σ t hh hη hσ ht
  have ht0 : 0 < t := by linarith
  apply hcone
  · rw [exterior_ray_abs_im h η hσ ht0.le]
    exact ht.le
  · rw [exterior_ray_abs_im h η hσ ht0.le,exterior_ray_re]
    have hb : |h+η*t| ≤ |h|+|η| * t := by simpa [abs_mul,abs_of_pos ht0] using abs_add_le h (η*t)
    have hm := mul_le_mul_of_nonneg_right hη ht0.le
    linarith

theorem exterior_inverse_square_integrable {B : ℝ} (hB : 0 < B) (C : ℝ) :
    IntegrableOn (fun t : ℝ => C/t^2) (Ioi B) ∧
      (∫ t in Ioi B, C/t^2) = C/B := by
  have he : (fun t : ℝ => C/t^2) = fun t : ℝ => C*t^(-2:ℝ) := by
    ext t
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
    norm_num [div_eq_mul_inv,zpow_neg,zpow_ofNat]
  rw [he]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hB).const_mul C,?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hB]
  norm_num [Real.rpow_neg_one,div_eq_mul_inv]

/-- Actual physical far-tail integral, UNIFORM in both vertical directions
and in a fixed cone of tilted rays, including those that enter Re X<0.
No generic inverse-square estimate is assumed by the caller. -/
theorem exterior_far_physical_ray_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ B C : ℝ, 8 < B ∧ 0 < C ∧ ∀ h η σ : ℝ, |h| ≤ 1 → |η| ≤ 1/4 →
      (σ = 1 ∨ σ = -1) →
        IntegrableOn (fun t => ‖exteriorFarPotential p ell (exteriorRayPoint h η σ t)‖) (Ioi B) ∧
        (∫ t in Ioi B, ‖exteriorFarPotential p ell (exteriorRayPoint h η σ t)‖) ≤ C/B := by
  obtain ⟨B,hB,hdom⟩ := exterior_ray_far_domain
  obtain ⟨C,hC,hbound⟩ := exterior_far_physical_tail p ell hell
  refine ⟨B,C,hB,hC,?_⟩
  intro h η σ hh hη hσ
  have hB0 : 0 < B := by linarith
  have hmap (t : ℝ) (ht : t ∈ Ioi B) := hdom h η σ t hh hη hσ ht
  have hq : ContinuousOn (fun t => ‖exteriorFarPotential p ell (exteriorRayPoint h η σ t)‖) (Ioi B) :=
    (((exterior_far_potential_analytic p ell hell).continuousOn).comp
      (by unfold exteriorRayPoint; fun_prop) hmap).norm
  have hpoint (t : ℝ) (ht : t ∈ Ioi B) :
      ‖exteriorFarPotential p ell (exteriorRayPoint h η σ t)‖ ≤ C/t^2 := by
    have ht0 : 0 < t := hB0.trans ht
    have hn : t ≤ ‖exteriorRayPoint h η σ t‖ := by
      have hh := Complex.abs_im_le_norm (exteriorRayPoint h η σ t)
      rwa [exterior_ray_abs_im h η hσ ht0.le] at hh
    have hn0 : 0 < ‖exteriorRayPoint h η σ t‖ := ht0.trans_le hn
    apply (hbound _ (hmap t ht)).trans
    exact div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht0)
      (pow_le_pow_left₀ ht0.le hn 2)
  obtain ⟨hi,he⟩ := exterior_inverse_square_integrable hB0 C
  have hiq : IntegrableOn (fun t => ‖exteriorFarPotential p ell (exteriorRayPoint h η σ t)‖) (Ioi B) := by
    apply hi.mono' (hq.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hpoint t ht
  refine ⟨hiq,?_⟩
  rw [←he]
  exact integral_mono_ae hiq hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpoint t ht)

end RWZ
