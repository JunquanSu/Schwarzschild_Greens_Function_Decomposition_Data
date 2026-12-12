import RWZ.NonLatticeCutPoleFarPhase
import Mathlib.Analysis.Complex.RealDeriv

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter intervalIntegral Complex NegativeRadialJost
open scoped Topology

noncomputable def density (L : ℝ) (β : ℝ) (y x : ℝ) : ℂ :=
  measureCoefficient L (line y x)*envelope L β (line y x)

noncomputable def weightedDensity (L : ℝ) (β : ℝ) (y x : ℝ) : ℂ :=
  Complex.exp ((β:ℂ)*phase (line y x))*density L β y x

theorem density_continuousOn {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) (y : ℝ) :
    ContinuousOn (density L β y) (Iio (-cutoff L β)) := by
  have ha := cutoff_ge_one L β
  have hm : ContinuousOn (measureCoefficient L) (domain (cutoff L β)) := by
    intro r hr
    exact (measure_analytic L (far_radial_nonzero (by linarith) hr)).continuousAt.continuousWithinAt
  exact (hm.mul (envelope_analytic_bound hL hβ).1.continuousOn).comp
    (by unfold line;fun_prop) (by intro x hx;simpa only [domain,mem_setOf_eq,line_re] using hx)

theorem weighted_density_continuousOn {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) (y : ℝ) :
    ContinuousOn (weightedDensity L β y) (Iio (-cutoff L β)) := by
  have hp : ContinuousOn (fun x : ℝ=>phase (line y x)) (Iio (-cutoff L β)) := by
    have hg : ContinuousOn phase (domain (cutoff L β)) := by
      intro r hr
      have ha := cutoff_ge_one L β
      exact (phase_analytic (by have : r.re< -cutoff L β := hr;linarith)).continuousAt.continuousWithinAt
    exact hg.comp (by unfold line;fun_prop)
      (by intro x hx;simpa only [domain,mem_setOf_eq,line_re] using hx)
  exact ((continuous_const.continuousOn.mul hp).cexp).mul (density_continuousOn hL hβ y)

theorem density_shift_bound {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {y x t : ℝ} (hx : x< -cutoff L β) (ht : 0≤t) :
    ‖density L β y (x-t)‖≤2*(L+3)/(cutoff L β+t)^2 := by
  have hr : line y x∈domain (cutoff L β) := by simpa only [domain,mem_setOf_eq,line_re] using hx
  rw [density,←line_shift,norm_mul]
  calc
    _ ≤ ((L+3)/(cutoff L β+t)^2)*2 := mul_le_mul
      (measure_shift_bound hL (cutoff_ge_one L β) hr ht)
      (envelope_le_two hL hβ (shifted_left hr ht)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem past_densities_integrable {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L β) :
    IntegrableOn (density L β y) (Iic x) ∧ IntegrableOn (weightedDensity L β y) (Iic x) := by
  have hc := density_continuousOn hL hβ y
  have hw := weighted_density_continuousOn hL hβ y
  have hmap : MapsTo (fun t : ℝ=>x-t) (Ioi 0) (Iio (-cutoff L β)) := by
    intro t ht
    change x-t< -cutoff L β
    linarith [show 0<t from ht]
  have hcc := hc.comp (by fun_prop : ContinuousOn (fun t : ℝ=>x-t) (Ioi 0)) hmap
  have hwc := hw.comp (by fun_prop : ContinuousOn (fun t : ℝ=>x-t) (Ioi 0)) hmap
  have ha := cutoff_ge_one L β
  have hbase : IntegrableOn (fun t : ℝ=>1/(cutoff L β+t)^2) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (majorant_integral (by linarith : 0<cutoff L β)).1
  have hi : IntegrableOn (fun t : ℝ=>density L β y (x-t)) (Ioi 0) := by
    apply (hbase.const_mul (2*(L+3))).mono' (hcc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [mul_one_div] using density_shift_bound hL hβ hx (le_of_lt ht)
  have hwi : IntegrableOn (fun t : ℝ=>weightedDensity L β y (x-t)) (Ioi 0) := by
    apply (hi.norm.const_mul ‖Complex.exp ((β:ℂ)*phase (line y x))‖).mono'
      (hwc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖weightedDensity L β y (x-t)‖≤_
    rw [weightedDensity,norm_mul,←line_shift]
    exact mul_le_mul_of_nonneg_right (weighted_phase_bound hβ.le (by
      have : 1≤cutoff L β := cutoff_ge_one L β
      simp only [line_re];linarith) (le_of_lt ht)) (norm_nonneg _)
  exact ⟨integrableOn_Iic_iff_integrableOn_Iio.mpr ((past_integrable_iff _ x).mp hi),
    integrableOn_Iic_iff_integrableOn_Iio.mpr ((past_integrable_iff _ x).mp hwi)⟩


end RWZ.NonLatticeCutPole.Far
