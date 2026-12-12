import RWZ.NegativeRadialJostPhase
import Mathlib.Analysis.Complex.RealDeriv

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter intervalIntegral Complex
open scoped Topology

noncomputable def density (L : ℝ) (N : ℕ) (y x : ℝ) : ℂ :=
  measureCoefficient L (line y x)*envelope L N (line y x)

noncomputable def weightedDensity (L : ℝ) (N : ℕ) (y x : ℝ) : ℂ :=
  Complex.exp ((N:ℂ)*phase (line y x))*density L N y x

theorem density_continuousOn {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (y : ℝ) :
    ContinuousOn (density L N y) (Iio (-cutoff L N)) := by
  have ha := cutoff_ge_one L N
  have hm : ContinuousOn (measureCoefficient L) (domain (cutoff L N)) := by
    intro r hr
    exact (measure_analytic L (far_radial_nonzero (by linarith) hr)).continuousAt.continuousWithinAt
  exact (hm.mul (envelope_analytic_bound hL hN).1.continuousOn).comp
    (by unfold line;fun_prop) (by intro x hx;simpa only [domain,mem_setOf_eq,line_re] using hx)

theorem weighted_density_continuousOn {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (y : ℝ) :
    ContinuousOn (weightedDensity L N y) (Iio (-cutoff L N)) := by
  have hp : ContinuousOn (fun x : ℝ=>phase (line y x)) (Iio (-cutoff L N)) := by
    have hg : ContinuousOn phase (domain (cutoff L N)) := by
      intro r hr
      have ha := cutoff_ge_one L N
      exact (phase_analytic (by have : r.re< -cutoff L N := hr;linarith)).continuousAt.continuousWithinAt
    exact hg.comp (by unfold line;fun_prop)
      (by intro x hx;simpa only [domain,mem_setOf_eq,line_re] using hx)
  exact ((continuous_const.continuousOn.mul hp).cexp).mul (density_continuousOn hL hN y)

theorem density_shift_bound {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {y x t : ℝ} (hx : x< -cutoff L N) (ht : 0≤t) :
    ‖density L N y (x-t)‖≤2*(L+3)/(cutoff L N+t)^2 := by
  have hr : line y x∈domain (cutoff L N) := by simpa only [domain,mem_setOf_eq,line_re] using hx
  rw [density,←line_shift,norm_mul]
  calc
    _ ≤ ((L+3)/(cutoff L N+t)^2)*2 := mul_le_mul
      (measure_shift_bound hL (cutoff_ge_one L N) hr ht)
      (envelope_le_two hL hN (shifted_left hr ht)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem past_densities_integrable {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L N) :
    IntegrableOn (density L N y) (Iic x) ∧ IntegrableOn (weightedDensity L N y) (Iic x) := by
  have hc := density_continuousOn hL hN y
  have hw := weighted_density_continuousOn hL hN y
  have hmap : MapsTo (fun t : ℝ=>x-t) (Ioi 0) (Iio (-cutoff L N)) := by
    intro t ht
    change x-t< -cutoff L N
    linarith [show 0<t from ht]
  have hcc := hc.comp (by fun_prop : ContinuousOn (fun t : ℝ=>x-t) (Ioi 0)) hmap
  have hwc := hw.comp (by fun_prop : ContinuousOn (fun t : ℝ=>x-t) (Ioi 0)) hmap
  have ha := cutoff_ge_one L N
  have hbase : IntegrableOn (fun t : ℝ=>1/(cutoff L N+t)^2) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp (majorant_integral (by linarith : 0<cutoff L N)).1
  have hi : IntegrableOn (fun t : ℝ=>density L N y (x-t)) (Ioi 0) := by
    apply (hbase.const_mul (2*(L+3))).mono' (hcc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [mul_one_div] using density_shift_bound hL hN hx (le_of_lt ht)
  have hwi : IntegrableOn (fun t : ℝ=>weightedDensity L N y (x-t)) (Ioi 0) := by
    apply (hi.norm.const_mul ‖Complex.exp ((N:ℂ)*phase (line y x))‖).mono'
      (hwc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖weightedDensity L N y (x-t)‖≤_
    rw [weightedDensity,norm_mul,←line_shift]
    exact mul_le_mul_of_nonneg_right (weighted_phase_bound N (by
      have : 1≤cutoff L N := cutoff_ge_one L N
      simp only [line_re];linarith) (le_of_lt ht)) (norm_nonneg _)
  exact ⟨integrableOn_Iic_iff_integrableOn_Iio.mpr ((past_integrable_iff _ x).mp hi),
    integrableOn_Iic_iff_integrableOn_Iio.mpr ((past_integrable_iff _ x).mp hwi)⟩

/-- Local FTC at an interior horizontal point; only the actual past is
integrated, so no unproved continuation beyond the halfplane is used. -/
theorem horizontal_primitive_hasDeriv {g : ℝ→ℂ} {b x : ℝ}
    (hc : ContinuousOn g (Iio b)) (hi : ∀u<b,IntegrableOn g (Iic u)) (hx : x<b) :
    HasDerivAt (fun u=>∫v in Iic u,g v) (g x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    (by simp : IntervalIntegrable g volume x x)
    (hc.stronglyMeasurableAtFilter isOpen_Iio x hx)
    (hc.continuousAt (isOpen_Iio.mem_nhds hx))
  have he : (fun u=>(∫v in Iic x,g v)+(∫v in x..u,g v)) =ᶠ[𝓝 x]
      (fun u=>∫v in Iic u,g v) := by
    filter_upwards [eventually_lt_nhds hx] with u hu
    have h := integral_Iic_sub_Iic (hi x hx) (hi u hu)
    exact (sub_eq_iff_eq_add'.mp h).symm
  exact (hd.const_add _).congr_of_eventuallyEq he.symm

end RWZ.NegativeRadialJost
