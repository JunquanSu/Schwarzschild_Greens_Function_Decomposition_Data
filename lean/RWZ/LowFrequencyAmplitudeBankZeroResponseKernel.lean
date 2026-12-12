import RWZ.LowFrequencyAmplitudeBankZeroResponseScale

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual static physical response column, continuously truncated on
the ordered ray. No inverse action is assigned by this definition. -/
noncomputable def lowFrequencyAmplitudeZeroResponseKernel (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t)
    (exteriorRayPoint A 0 σ (max t u))*
      lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)*
        lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)

theorem low_frequency_amplitude_zero_response_kernel_zero (ell : ℕ) (A σ : ℝ)
    {t u : ℝ} (htu : u≤t) : lowFrequencyAmplitudeZeroResponseKernel ell A σ t u=0 := by
  simp only [lowFrequencyAmplitudeZeroResponseKernel,max_eq_left htu,
    low_frequency_amplitude_zero_response_green_diagonal,mul_zero,zero_mul,zero_div]

theorem low_frequency_amplitude_zero_response_spatial_residual_bound (ell : ℕ)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0<C ∧ ∀ u : ℝ, 0≤u →
      ‖lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)‖≤C/(1+u)^3 := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  refine ⟨C,hC,?_⟩
  intro u hu
  have hlim := ((low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ u).tendsto.mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).norm
  have hb : ‖lowFrequencyAmplitudeVerticalR ell 0 A σ u‖≤C/(1+u)^3 := by
    apply le_of_tendsto hlim
    filter_upwards [he] with ν hν
    exact hν u hu
  simpa only [low_frequency_amplitude_vertical_R_sign ell 0 A u hσ,Complex.ofReal_zero,neg_zero,norm_neg] using hb

theorem low_frequency_amplitude_zero_response_kernel_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ t u : ℝ, 0≤t → t≤u →
      ‖lowFrequencyAmplitudeZeroResponseKernel ell A σ t u‖≤D/(1+u)^2 := by
  obtain ⟨G,hG,hgreen⟩ := low_frequency_amplitude_zero_response_green_scale_bound ell hell hA hσ
  obtain ⟨c,C,hc,hC,hgeo⟩ := low_frequency_amplitude_zero_response_radial_bounds hA hσ
  obtain ⟨R,hR,hres⟩ := low_frequency_amplitude_zero_response_spatial_residual_bound ell hA hσ
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  refine ⟨G*C*R,by positivity,?_⟩
  intro t u ht htu
  have hu : 0≤u := ht.trans htu
  have hp : 0<1+u := by linarith
  have hid : lowFrequencyAmplitudeZeroResponseKernel ell A σ t u=
      speed σ*(lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ u)*
        lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t))*
            lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u) := by
    rw [lowFrequencyAmplitudeZeroResponseKernel,max_eq_right htu]
    ring
  rw [hid,norm_mul,norm_mul,hv,one_mul]
  calc
    _ ≤ (G*‖lowFrequencyAmplitudeZeroResponseRho A σ u‖)*(R/(1+u)^3) :=
      mul_le_mul (hgreen t u ht htu) (hres u hu) (norm_nonneg _) (by positivity)
    _ ≤ (G*(C*(1+u)))*(R/(1+u)^3) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hgeo u hu).2 hG.le) (by positivity)
    _ = _ := by field_simp [hp.ne'];ring

/-- Continuity is derived for the actual fields on the whole fixed
vertical line, so later clamping preserves genuine operator continuity. -/
theorem low_frequency_amplitude_zero_response_kernel_continuous (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    (∀ t : ℝ, Continuous (lowFrequencyAmplitudeZeroResponseKernel ell A σ t)) ∧
      ∀ u : ℝ, Continuous (fun t => lowFrequencyAmplitudeZeroResponseKernel ell A σ t u) := by
  have hZ (t : ℝ) : 0<(exteriorRayPoint A 0 σ t).re := by simpa [exterior_ray_re] using hA
  have hH : Continuous (fun t : ℝ => StaticHorizonComplex.value ell (exteriorRayPoint A 0 σ t)) :=
    continuous_iff_continuousAt.mpr (fun t => (low_frequency_amplitude_vertical_comp_derivative A σ t
      (StaticHorizonComplex.value_hasDeriv ell (Or.inl (hZ t)))).continuousAt)
  have hV : Continuous (fun t : ℝ => StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t)) :=
    continuous_iff_continuousAt.mpr (fun t => (low_frequency_amplitude_vertical_comp_derivative A σ t
      (StaticInfinityComplex.value_hasDeriv ell hell (hZ t))).continuousAt)
  have hM : Continuous (fun t : ℝ => lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)) :=
    (low_frequency_amplitude_vertical_M_continuous ell 0 (σ:=σ) hA).congr
      (fun t => (low_frequency_amplitude_zero_response_M_dictionary ell A σ t).symm)
  have hR : Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ t)) := by
    apply (low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA).neg.congr
    intro t
    simp only [low_frequency_amplitude_vertical_R_sign ell 0 A t hσ,neg_neg,Complex.ofReal_zero,neg_zero]
  constructor
  · intro t
    have hm : Continuous (fun u : ℝ => max t u) := continuous_const.max continuous_id
    have hg : Continuous (fun u : ℝ => lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t)
        (exteriorRayPoint A 0 σ (max t u))) :=
      ((continuous_const.mul (hV.comp hm)).sub (continuous_const.mul (hH.comp hm))).div_const _
    exact (((continuous_const.mul hg).mul hR).mul hM).div_const _
  · intro u
    have hm : Continuous (fun t : ℝ => max t u) := continuous_id.max continuous_const
    have hg : Continuous (fun t : ℝ => lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t)
        (exteriorRayPoint A 0 σ (max t u))) :=
      ((hH.mul (hV.comp hm)).sub (hV.mul (hH.comp hm))).div_const _
    exact (((continuous_const.mul hg).mul continuous_const).mul continuous_const).div hM
      (fun t => low_frequency_amplitude_zero_response_M_ne_zero ell (hZ t))

end RWZ
