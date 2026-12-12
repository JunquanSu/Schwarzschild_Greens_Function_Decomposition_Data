import RWZ.LowFrequencyAmplitudeNormalizationComplexUniqueness
import RWZ.StaticInfinityComplex

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- The SAME actual zero profile on BOTH physical vertical banks is the
restriction of ONE holomorphic static-UP field. Absolute normalization is
the frozen actual v6 result. The whole complex ODE and real restriction are
constructed frozen inputs, not desired matching/analyticity hypotheses. -/
theorem low_frequency_amplitude_normalization_actual_complex_state (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    (lowFrequencyAmplitudeNormalizationY ell A σ t,lowFrequencyAmplitudeNormalizationJ ell A σ t)=
      lowFrequencyActualUPConstant ell •
        (StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t),
          StaticInfinityComplex.first ell (exteriorRayPoint A 0 σ t)) := by
  let Z := fun u : ℝ => exteriorRayPoint A 0 σ u
  let f : ℝ → RadialState := fun u =>
    (lowFrequencyAmplitudeNormalizationY ell A σ u-lowFrequencyActualUPConstant ell*StaticInfinityComplex.value ell (Z u),
     lowFrequencyAmplitudeNormalizationJ ell A σ u-lowFrequencyActualUPConstant ell*StaticInfinityComplex.first ell (Z u))
  have hZ (u : ℝ) : 0<(Z u).re := by simpa [Z,exterior_ray_re] using hA
  have hZc : Continuous Z := by dsimp [Z]; unfold exteriorRayPoint; fun_prop
  have hq : Continuous (fun u : ℝ => exteriorPotential .axial ell (Z u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (exterior_potential_analytic .axial ell hell (Z u) (Or.inl (hZ u))).continuousAt.comp hZc.continuousAt
  have hd (u : ℝ) (hu : 0≤u) : HasDerivAt f
      (speed σ*(f u).2,(speed σ*exteriorPotential .axial ell (Z u))*(f u).1) u := by
    have hn := low_frequency_amplitude_normalization_state_rows ell hell hA hσ hu
    have hv := low_frequency_amplitude_vertical_comp_derivative A σ u
      (StaticInfinityComplex.value_hasDeriv ell hell (hZ u))
    have hj := low_frequency_amplitude_vertical_comp_derivative A σ u
      (StaticInfinityComplex.first_hasDeriv ell hell (hZ u))
    apply ((hn.1.sub (hv.const_mul (lowFrequencyActualUPConstant ell))).prodMk
      (hn.2.sub (hj.const_mul (lowFrequencyActualUPConstant ell)))).congr_deriv
    apply Prod.ext <;> dsimp [f,Z] <;> ring
  have hf : f 0=0 := by
    have hreal := StaticInfinityComplex.actual_real_rows ell hell hA
    have hz0 : Z (0:ℝ)=(A:ℂ) := by simp [Z,exteriorRayPoint]
    change (lowFrequencyAmplitudeNormalizationY ell A σ 0,lowFrequencyAmplitudeNormalizationJ ell A σ 0)-
      lowFrequencyActualUPConstant ell • (StaticInfinityComplex.value ell (Z 0),StaticInfinityComplex.first ell (Z 0))=0
    rw [hz0,hreal.1,hreal.2]
    exact sub_eq_zero.mpr (low_frequency_amplitude_normalization_complex_state_anchor ell hell hA hσ)
  have hz := low_frequency_amplitude_normalization_complex_zero_unique
    (a:=fun _ : ℝ => speed σ) (b:=fun u : ℝ => speed σ*exteriorPotential .axial ell (Z u))
    continuous_const (continuous_const.mul hq) hd hf ht
  change (lowFrequencyAmplitudeNormalizationY ell A σ t,lowFrequencyAmplitudeNormalizationJ ell A σ t)-
    lowFrequencyActualUPConstant ell • (StaticInfinityComplex.value ell (Z t),StaticInfinityComplex.first ell (Z t))=0 at hz
  exact sub_eq_zero.mp hz

theorem low_frequency_amplitude_actual_zero_profile_complex_rows (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    (lowFrequencyAmplitudeVerticalZeroProfile ell A σ t,lowFrequencyAmplitudeVerticalZeroFirst ell A σ t)=
      lowFrequencyActualUPConstant ell •
        (StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t),
          StaticInfinityComplex.first ell (exteriorRayPoint A 0 σ t)) := by
  have h := low_frequency_amplitude_normalization_actual_complex_state ell hell hA hσ ht
  have hp := low_frequency_amplitude_normalization_profile_rows ell hell hA hσ ht
  rwa [hp.1,hp.2] at h

theorem low_frequency_amplitude_actual_zero_ratio_complex_field (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    lowFrequencyAmplitudeVerticalM ell 0 A σ t*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
      lowFrequencyActualUPConstant ell*StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t) := by
  have h := congrArg Prod.fst (low_frequency_amplitude_actual_zero_profile_complex_rows ell hell hA hσ ht)
  simpa only [lowFrequencyAmplitudeVerticalZeroProfile,Prod.smul_mk,Prod.fst,smul_eq_mul] using h

/-- A common analytic SPATIAL field for both actual zero profiles is an
output. This does not assert a shared first frequency jet/log remainder. -/
theorem low_frequency_amplitude_actual_zero_profile_common_holomorphic_field (ell : ℕ) (hell : 2≤ell) :
    ∃ F J : ℂ → ℂ,
      AnalyticOnNhd ℂ F StaticInfinityComplex.domain ∧ AnalyticOnNhd ℂ J StaticInfinityComplex.domain ∧
      (∀ Z ∈ StaticInfinityComplex.domain, HasDerivAt F (J Z) Z ∧
        HasDerivAt J (exteriorPotential .axial ell Z*F Z) Z) ∧
      ∀ A σ t : ℝ, 0<A → (σ=1 ∨ σ= -1) → 0≤t →
        (lowFrequencyAmplitudeVerticalZeroProfile ell A σ t,lowFrequencyAmplitudeVerticalZeroFirst ell A σ t)=
          (F (exteriorRayPoint A 0 σ t),J (exteriorRayPoint A 0 σ t)) := by
  refine ⟨fun Z => lowFrequencyActualUPConstant ell*StaticInfinityComplex.value ell Z,
    fun Z => lowFrequencyActualUPConstant ell*StaticInfinityComplex.first ell Z,?_,?_,?_,?_⟩
  · exact analyticOnNhd_const.mul (StaticInfinityComplex.value_analytic ell hell)
  · exact analyticOnNhd_const.mul (StaticInfinityComplex.first_analytic ell hell)
  · intro Z hZ
    refine ⟨(StaticInfinityComplex.value_hasDeriv ell hell hZ).const_mul _,?_⟩
    apply ((StaticInfinityComplex.first_hasDeriv ell hell hZ).const_mul (lowFrequencyActualUPConstant ell)).congr_deriv
    ring
  · intro A σ t hA hσ ht
    simpa only [Prod.smul_mk,smul_eq_mul] using
      low_frequency_amplitude_actual_zero_profile_complex_rows ell hell hA hσ ht

end RWZ
