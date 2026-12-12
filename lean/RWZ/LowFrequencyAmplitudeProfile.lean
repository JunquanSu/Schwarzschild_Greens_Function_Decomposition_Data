import RWZ.LowFrequencyAmplitudeParameter

namespace RWZ
open Set Filter
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroProfile (ell : ℕ) (X : ℝ) : ℂ :=
  lowFrequencyAmplitudeReference ell 0 X*
    lowFrequencyAmplitudeComparisonRatio ell 0 (lowFrequencyAmplitudeConeZero ell).property X

theorem low_frequency_amplitude_reference_zero (ell : ℕ) (X : ℝ) :
    lowFrequencyAmplitudeReference ell 0 X = lowFrequencyActualUPConstant ell/(exteriorRho X:ℂ)^ell := by
  simp [lowFrequencyAmplitudeReference,lowFrequencyAmplitudeEnvelope,low_frequency_amplitude_complex_zero]

/-- ACTUAL scaled UP has a derived zero profile on each genuine closed
right-half-plane bank cone. Static identification is a separate consumer. -/
theorem low_frequency_amplitude_actual_profile_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X : ℝ} (hX : 0 ≤ X) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.value .axial ell σ a.val X)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell)) (𝓝 (lowFrequencyAmplitudeZeroProfile ell X)) := by
  have hm : Tendsto (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeReference ell a.val X)
      (𝓝 (lowFrequencyAmplitudeConeZero ell)) (𝓝 (lowFrequencyAmplitudeReference ell 0 X)) :=
    ((low_frequency_amplitude_reference_parameter_continuous ell X).comp continuous_subtype_val).continuousAt.tendsto
  have he := low_frequency_amplitude_comparison_parameter_limit ell X
  have h : Tendsto (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeReference ell a.val X*
      lowFrequencyAmplitudeComparisonRatio ell a.val a.property X)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell)) (𝓝 (lowFrequencyAmplitudeZeroProfile ell X)) :=
    (hm.mul he).mono_left nhdsWithin_le_nhds
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hid := low_frequency_amplitude_actual_ratio_eq_comparison ell hell hσ a.property ha.1 ha.2 hX
  change a.val^ell*ContinuedUP.value .axial ell σ a.val X/lowFrequencyAmplitudeReference ell a.val X = _ at hid
  have hx := (div_eq_iff (low_frequency_amplitude_reference_ne_zero ell a.property X)).mp hid
  simpa only [mul_comm] using hx.symm

theorem low_frequency_amplitude_actual_positive_profile (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℝ} (hX : 0 ≤ X) :
    Tendsto (fun s : ℝ => (s:ℂ)^ell*ContinuedUP.value .axial ell 1 (s:ℂ) X)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeZeroProfile ell X)) := by
  let a := fun s : ℝ => (⟨((max s 0:ℝ):ℂ),low_frequency_amplitude_sector_positive_real ell
    (le_max_right s 0)⟩ : LowFrequencyAmplitudeCone ell)
  have hc : Continuous a :=
    (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).subtype_mk _
  have hzero : a (0:ℝ) = lowFrequencyAmplitudeConeZero ell := by
    apply Subtype.ext
    simp [a,lowFrequencyAmplitudeConeZero]
  have ht := (hc.tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rw [hzero] at ht
  have hb : Tendsto a (𝓝[>] (0:ℝ))
      (𝓝[{b : LowFrequencyAmplitudeCone ell | b.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping b.val 1).re}]
        (lowFrequencyAmplitudeConeZero ell)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    dsimp [a]
    rw [max_eq_left hs.le]
    exact ⟨Complex.ofReal_ne_zero.mpr hs.ne',by simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]⟩
  have h := (low_frequency_amplitude_actual_profile_limit ell hell (σ:=1) (Or.inl rfl) hX).comp hb
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp [a,max_eq_left hs.le]

theorem low_frequency_amplitude_profile_normalized (ell : ℕ) :
    Tendsto (fun X => (exteriorRho X:ℂ)^ell*lowFrequencyAmplitudeZeroProfile ell X)
      atTop (𝓝 (lowFrequencyActualUPConstant ell)) := by
  have h := (low_frequency_amplitude_comparison_ratio_unit ell
    (lowFrequencyAmplitudeConeZero ell).property).const_mul (lowFrequencyActualUPConstant ell)
  simp only [mul_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro X
  dsimp only
  rw [lowFrequencyAmplitudeZeroProfile,low_frequency_amplitude_reference_zero]
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  field_simp [hr]
  exact Or.inl rfl

theorem low_frequency_amplitude_profile_eventually_ne_zero (ell : ℕ) :
    ∀ᶠ X : ℝ in atTop, lowFrequencyAmplitudeZeroProfile ell X ≠ 0 := by
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  filter_upwards [(low_frequency_amplitude_profile_normalized ell).eventually_ne hc] with X hX
  intro he
  rw [he,mul_zero] at hX
  exact hX rfl

end RWZ
