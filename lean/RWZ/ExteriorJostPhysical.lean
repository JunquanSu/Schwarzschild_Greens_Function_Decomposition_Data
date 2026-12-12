import RWZ.ExteriorJostState
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral


namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Real Complex
open scoped Topology

/-- This is the actual potential on the WHOLE vertical line, reflected
in its real parameter. For x<=0 it is exactly v^2 Q(h-v*x), v=i*sigma.
Both spatial tails, rather than an artificial extension, prove L1. -/
noncomputable def rayPotential (p : Parity) (ell : ℕ) (h σ x : ℝ) : ℂ :=
  -exteriorPotential p ell (exteriorRayPoint h 0 σ (-x))

theorem ray_potential_norm (p : Parity) (ell : ℕ) (h σ x : ℝ) :
    ‖rayPotential p ell h σ x‖ = exteriorVerticalDensity p ell h σ (-x) := by
  simp only [rayPotential,norm_neg,exteriorVerticalDensity]

theorem ray_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) (σ : ℝ) : Continuous (rayPotential p ell h σ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hr : exteriorRayPoint h 0 σ (-x) ∈ exteriorAnalyticDomain := by
    left
    change 0 < (exteriorRayPoint h 0 σ (-x)).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hh
  change ContinuousAt (fun y : ℝ => -exteriorPotential p ell (exteriorRayPoint h 0 σ (-y))) x
  exact (ContinuousAt.comp (f := fun y : ℝ => exteriorRayPoint h 0 σ (-y))
    (exterior_potential_analytic p ell hell _ hr).continuousAt
    (show ContinuousAt (fun x => exteriorRayPoint h 0 σ (-x)) x by
      unfold exteriorRayPoint; fun_prop)).neg

theorem vertical_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) :
    IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioi 0) := by
  obtain ⟨R,hR,hcone⟩ := exterior_far_vertical_cone
  obtain ⟨C,hC,hfar⟩ := exterior_physical_tail p ell hell
  let B := max R (2*|h|+2)
  have hB0 : 0 < B := by dsimp [B]; linarith [le_max_left R (2*|h|+2)]
  have hc := exterior_vertical_density_continuous p ell hell hh σ
  have hb (t : ℝ) (ht : t ∈ Ioi B) : exteriorVerticalDensity p ell h σ t ≤ C/t^2 := by
    have ht0 : 0 < t := hB0.trans ht
    have hdom : exteriorRayPoint h 0 σ t ∈ exteriorFarDomain := by
      apply hcone
      · rw [exterior_ray_abs_im h 0 hσ ht0.le]
        exact (le_max_left R (2*|h|+2)).trans ht.le
      · rw [exterior_ray_abs_im h 0 hσ ht0.le,exterior_ray_re,zero_mul,add_zero]
        have hm := le_max_right R (2*|h|+2)
        have htB : max R (2*|h|+2) < t := ht
        linarith
    have hn : t ≤ ‖exteriorRayPoint h 0 σ t‖ := by
      have hi := Complex.abs_im_le_norm (exteriorRayPoint h 0 σ t)
      rwa [exterior_ray_abs_im h 0 hσ ht0.le] at hi
    exact (hfar _ hdom).trans
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht0) (pow_le_pow_left₀ ht0.le hn 2))
  have hit := (exterior_tail_integral_majorized hB0 hc.continuousOn
    (fun _ _ => exterior_vertical_density_nonneg p ell h σ _) hb).1
  have hif : IntegrableOn (exteriorVerticalDensity p ell h σ) (Ioc (0:ℝ) B) :=
    (hc.intervalIntegrable 0 B).1
  rw [←Ioc_union_Ioi_eq_Ioi hB0.le]
  exact hif.union hit

theorem vertical_density_reflect (p : Parity) (ell : ℕ) (h σ t : ℝ) :
    exteriorVerticalDensity p ell h σ (-t) = exteriorVerticalDensity p ell h (-σ) t := by
  unfold exteriorVerticalDensity exteriorRayPoint
  congr 2
  push_cast
  ring

theorem ray_potential_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) :
    Integrable (rayPotential p ell h σ) := by
  have hc := ray_potential_continuous p ell hell hh σ
  have hσn : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num
  have hp := vertical_integrable p ell hell hh hσn
  have hci : IntegrableOn (exteriorVerticalDensity p ell h σ) (Ici (-(0:ℝ))) := by
    simpa only [neg_zero] using integrableOn_Ici_iff_integrableOn_Ioi.mpr
      (vertical_integrable p ell hell hh hσ)
  have hn : IntegrableOn (fun x => exteriorVerticalDensity p ell h σ (-x)) (Iic (0:ℝ)) :=
    hci.comp_neg_Iic
  have hpn : IntegrableOn (fun x => ‖rayPotential p ell h σ x‖) (Ioi 0) := by
    simpa only [ray_potential_norm,vertical_density_reflect] using hp
  have hnn : IntegrableOn (fun x => ‖rayPotential p ell h σ x‖) (Iic 0) := by
    simpa only [ray_potential_norm] using hn
  have hi : Integrable (fun x => ‖rayPotential p ell h σ x‖) := by
    have hu := hnn.union hpn
    rwa [Iic_union_Ioi,integrableOn_univ] at hu
  exact (integrable_norm_iff hc.aestronglyMeasurable).mp hi

theorem ray_past_mass (p : Parity) (ell : ℕ) (h σ x : ℝ) :
    pastMass (rayPotential p ell h σ) x =
      ∫ t in Ioi (-x), exteriorVerticalDensity p ell h σ t := by
  simp only [pastMass,GreenKernel.Volt.partialMass,ray_potential_norm,
    abs_of_nonneg (exterior_vertical_density_nonneg p ell h σ _)]
  exact integral_comp_neg_Iic x (exteriorVerticalDensity p ell h σ)

/-- The actual one-sided ordered mass, not the full two-tail mass, is
bounded by the already proved physical C/h. -/
theorem physical_ray_mass_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ h σ x : ℝ, 0 < h → h ≤ 1 →
      (σ = 1 ∨ σ = -1) → x ≤ 0 → pastMass (rayPotential p ell h σ) x ≤ C/h := by
  obtain ⟨C,hC,hb⟩ := exterior_physical_vertical_integral p ell hell
  refine ⟨C,hC,?_⟩
  intro h σ x hh hh1 hσ hx
  rw [ray_past_mass]
  apply le_trans _ (hb h σ hh hh1 hσ).2
  apply setIntegral_mono_set (hb h σ hh hh1 hσ).1
    (Eventually.of_forall (fun _ => exterior_vertical_density_nonneg p ell h σ _))
  exact Filter.Eventually.of_forall (fun t ht => lt_of_le_of_lt (neg_nonneg.mpr hx) ht)

end RWZ.ExteriorJost
