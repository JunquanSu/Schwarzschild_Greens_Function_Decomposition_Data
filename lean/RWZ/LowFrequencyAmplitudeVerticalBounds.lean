import RWZ.LowFrequencyAmplitudeVerticalCalculus

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_continuous_right_bound {f : ℝ → ℂ} (hf : Continuous f)
    {L : ℝ} (hlim : Tendsto (fun t => ‖f t‖) atTop (𝓝 L)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B := by
  have he : ∀ᶠ t : ℝ in atTop, ‖f t‖ < |L|+1 :=
    hlim.eventually (eventually_lt_nhds (by linarith [le_abs_self L] : L < |L|+1))
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  let T := max b 0
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).bddAbove_image hf.norm.continuousOn
  refine ⟨max C (|L|+1)+1,by linarith [le_max_right C (|L|+1),abs_nonneg L],?_⟩
  intro t ht
  by_cases hT : t ≤ T
  · have h := hC ⟨t,⟨ht,hT⟩,rfl⟩
    linarith [le_max_left C (|L|+1)]
  · have h := hb t ((le_max_left b 0).trans (le_of_not_ge hT))
    linarith [le_max_right C (|L|+1)]

theorem low_frequency_amplitude_vertical_M_continuous (ell : ℕ) (ν : ℝ)
    {A σ : ℝ} (hA : 0 < A) : Continuous (lowFrequencyAmplitudeVerticalM ell ν A σ) := by
  change Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t))
  simpa only [low_frequency_amplitude_vertical_reference_dictionary,
    low_frequency_amplitude_vertical_line_dictionary] using
      SphericalSheetComparison.reference_vertical_continuous ell ν A σ hA

theorem low_frequency_amplitude_actual_vertical_regular (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      Continuous (lowFrequencyAmplitudeVerticalE ell ν A σ) ∧
      Continuous (lowFrequencyAmplitudeVerticalG ell ν A σ) ∧
      Continuous (lowFrequencyAmplitudeVerticalR ell ν A σ) ∧
      ∀ t : ℝ, lowFrequencyAmplitudeVerticalM ell ν A σ t ≠ 0 := by
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ,
    low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hsys hroot
  have hden (Z : ℂ) (hZ : Z.re=A) :
      (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z) ≠ 0 :=
    hroot Z (Or.inl (by change 0 < Z.re; rw [hZ]; exact hA)) hZ
  have hc := (spherical_sheet_line_continuous ell A ν hA hden).comp
    (continuous_const.mul continuous_id : Continuous (fun t : ℝ => σ*t))
  have hR : Continuous (lowFrequencyAmplitudeVerticalR ell ν A σ) := by
    change Continuous (fun t : ℝ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t))
    simpa only [low_frequency_amplitude_vertical_residual_dictionary,
      exteriorRayPoint,zero_mul,add_zero,Complex.ofReal_zero,zero_add] using
        (continuous_const.mul hc : Continuous (fun t => (speed σ)^2*
          sphericalSheetPerturbation ell ν ((A:ℂ)+(σ*t:ℝ)*Complex.I)))
  exact ⟨continuous_iff_continuousAt.mpr (fun t => (hsys t).2.1.continuousAt),
    continuous_iff_continuousAt.mpr (fun t => (hsys t).2.2.continuousAt),hR,fun t => (hsys t).1⟩

theorem low_frequency_amplitude_actual_vertical_M_norm_limit (ell : ℕ) (ν : ℝ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t => ‖lowFrequencyAmplitudeVerticalM ell ν A σ t‖) atTop
      (𝓝 (‖(-(ν:ℂ))^ell‖*Real.exp (ν*A))) := by
  have h := (low_frequency_amplitude_vertical_reference_unit_rows ell (-(ν:ℂ)) hA hσ).1.norm.mul_const
    (Real.exp (ν*A))
  have hp (t : ℝ) : ‖Complex.exp (-(-(ν:ℂ))*exteriorRayPoint A 0 σ t)‖=Real.exp (ν*A) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,exterior_ray_re]
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [norm_div,hp]
    exact div_mul_cancel₀ _ (Real.exp_ne_zero _))

/-- Both actual fixed-frequency comparison bounds are derived from
spatial unit/continuity. No uniform low-frequency UP bound is assumed. -/
theorem low_frequency_amplitude_actual_vertical_bounds (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∃ CE CM : ℝ, 0 < CE ∧ 0 < CM ∧
      (∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalE ell ν A σ t‖ ≤ CE) ∧
      (∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalM ell ν A σ t‖ ≤ CM) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_vertical_regular ell hell hA hσ]
    with ν hν hreg
  obtain ⟨CE,hCE,hE⟩ := low_frequency_amplitude_continuous_right_bound hreg.1
    (by simpa only [norm_one] using (low_frequency_amplitude_actual_vertical_E_unit ell hell hA hσ hν).norm)
  obtain ⟨CM,hCM,hM⟩ := low_frequency_amplitude_continuous_right_bound
    (low_frequency_amplitude_vertical_M_continuous ell ν hA)
    (low_frequency_amplitude_actual_vertical_M_norm_limit ell ν hA hσ)
  exact ⟨CE,CM,hCE,hCM,hE,hM⟩

end RWZ
