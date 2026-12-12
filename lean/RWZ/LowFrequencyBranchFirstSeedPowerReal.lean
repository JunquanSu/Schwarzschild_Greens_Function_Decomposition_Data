import RWZ.LowFrequencyBranchFirstSeedPowerTail

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter MeasureTheory
open scoped Topology

noncomputable def powerInfinity (F : ℂ→ℂ) : ℂ := limUnder atTop (fun x : ℝ => F (x:ℂ))

theorem power_real_integrable (n : ℕ) {f : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ f {Z:ℂ | 0<Z.re}) {R C : ℝ} (hR : 0<R) (_hC : 0≤C)
    (hb : ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^(n+2))
    {x : ℝ} (hx : R≤x) :
    IntegrableOn (fun u : ℝ => f (u:ℂ)) (Ioi x) ∧
      ‖∫ u : ℝ in Ioi x,f (u:ℂ)‖≤C/(((n+1:ℕ):ℝ)*x^(n+1)) := by
  have hxp : 0<x := hR.trans_le hx
  have hw : IntegrableOn (fun u : ℝ => C/u^(n+2)) (Ioi x) := by
    simpa only [mul_one_div] using (ordinary_power_tail n hxp).1.const_mul C
  have hc : ContinuousOn (fun u : ℝ => f (u:ℂ)) (Ioi x) := by
    intro u hu
    exact ((ha (u:ℂ) (hxp.trans hu)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi x),‖f (u:ℂ)‖≤C/u^(n+2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hup : 0<u := hxp.trans hu
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hup] using
      hb (u:ℂ) hup (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hup] using hx.trans hu.le)
  refine ⟨hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) hle,?_⟩
  have h := norm_integral_le_of_norm_le hw hle
  rw [show (fun u : ℝ => C/u^(n+2))=(fun u => C*(1/u^(n+2))) by funext;ring,
    integral_const_mul,(ordinary_power_tail n hxp).2] at h
  simpa only [mul_one_div] using h

theorem power_real_limit (n : ℕ) {f F : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ f {Z:ℂ | 0<Z.re})
    (hd : ∀ Z : ℂ,0<Z.re → HasDerivAt F (f Z) Z)
    {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hb : ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^(n+2)) :
    Tendsto (fun x : ℝ => F (x:ℂ)) atTop (𝓝 (powerInfinity F)) := by
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a:=R) (f':=fun x : ℝ => f (x:ℂ))
  · intro x hx
    exact (hd (x:ℂ) (hR.trans hx)).comp_ofReal
  · exact (power_real_integrable n ha hR hC hb le_rfl).1

theorem power_real_primitive_bound (n : ℕ) {f F : ℂ→ℂ}
    (ha : AnalyticOnNhd ℂ f {Z:ℂ | 0<Z.re})
    (hd : ∀ Z : ℂ,0<Z.re → HasDerivAt F (f Z) Z)
    {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hb : ∀ Z : ℂ,0<Z.re → R≤‖Z‖ → ‖f Z‖≤C/‖Z‖^(n+2))
    {x : ℝ} (hx : R≤x) :
    ‖F (x:ℂ)-powerInfinity F‖≤C/(((n+1:ℕ):ℝ)*x^(n+1)) := by
  have hi := power_real_integrable n ha hR hC hb hx
  have hdreal (u : ℝ) (hu : u∈Ici x) : HasDerivAt (fun u : ℝ => F (u:ℂ)) (f (u:ℂ)) u :=
    (hd (u:ℂ) ((hR.trans_le hx).trans_le hu)).comp_ofReal
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hdreal hi.1 (power_real_limit n ha hd hR hC hb)
  rw [norm_sub_rev,←he]
  exact hi.2

end RWZ.LowFrequencyBranchFirst.SeedBasis
