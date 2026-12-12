import RWZ.ExteriorJostODE

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem physical_ray_q_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) :
    Integrable (fun t => exteriorPotential p ell (exteriorRayPoint h 0 σ t)) := by
  have hi := ray_potential_integrable p ell hell hh hσ
  have hr := (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp
    hi.aestronglyMeasurable |>.2 hi
  have hn : Integrable (fun u : ℝ => -rayPotential p ell h σ (-u)) := hr.neg
  simpa only [rayPotential,neg_neg] using hn

theorem physical_outgoing_integrand_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    IntegrableOn (fun u => (1-Complex.exp (-2*damping s σ*(u-t:ℝ)))*
      exteriorPotential p ell (exteriorRayPoint h 0 σ u)*rayEnvelope p ell h σ s u) (Ioi t) := by
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hq := physical_ray_q_integrable p ell hell hh hσ
  have hE : Continuous (rayEnvelope p ell h σ s) :=
    (envelope_control hd hz hi hc).1.comp continuous_neg
  let A := Real.exp (mass (rayPotential p ell h σ)/‖damping s σ‖)
  have hm : AEStronglyMeasurable (fun u => (1-Complex.exp (-2*damping s σ*(u-t:ℝ)))*
      exteriorPotential p ell (exteriorRayPoint h 0 σ u)*rayEnvelope p ell h σ s u) :=
    (((show Continuous (fun u : ℝ => 1-Complex.exp (-2*damping s σ*(u-t:ℝ))) by fun_prop).aestronglyMeasurable.mul
      hq.aestronglyMeasurable).mul hE.aestronglyMeasurable)
  apply (hq.norm.integrableOn.const_mul (2*A)).mono' hm.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hk : ‖1-Complex.exp (-2*damping s σ*(u-t:ℝ))‖ ≤ 2 := by
    have he := complex_horizon_damping_bound hd (sub_nonneg.mpr hu.le)
    exact (norm_sub_le _ _).trans (by simpa only [norm_one] using (show 1+‖Complex.exp (-2*damping s σ*(u-t:ℝ))‖ ≤ 2 by linarith))
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (2*‖exteriorPotential p ell (exteriorRayPoint h 0 σ u)‖)*A :=
      mul_le_mul (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
        (envelope_uniform_bound hd hz hi hc (-u)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RWZ.ExteriorJost
