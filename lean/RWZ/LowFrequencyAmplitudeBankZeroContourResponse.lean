import RWZ.LowFrequencyAmplitudeBankZeroContourInfinity

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- The SAME actual S0 has a shared spatial primitive response at the
real anchor. Holomorphy and outer loggrowth belong to ONE source g;
the inverse formula, true ray L1 and shared infinity value are results. -/
theorem low_frequency_amplitude_actual_zero_contour_response (ell : ℕ) (hell : 2≤ell)
    {δ A σ : ℝ} (hδ : 0<δ) (hA : δ≤A) (hσ : σ=1 ∨ σ= -1)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A σ (fun u => g (exteriorRayPoint A 0 σ u)) 0=
      g (A:ℂ)-(lowFrequencyAmplitudeZeroContourInfinity ell (A:ℂ) g-
        lowFrequencyAmplitudeZeroContourPrimitive ell (A:ℂ) g (A:ℂ))/
          lowFrequencyAmplitudeZeroResponseM ell (A:ℂ) := by
  have hAp : 0<A := hδ.trans_le hA
  obtain ⟨hc,B,hB,hbound⟩ := low_frequency_amplitude_zero_contour_seed_ray hδ hA hσ hg hb
  have hs := low_frequency_amplitude_actual_zero_response_spatial ell hell hAp hσ hB.le hc hbound
    (t:=0) (by norm_num)
  have hzero : exteriorRayPoint A 0 σ 0=(A:ℂ) := by simp [exteriorRayPoint]
  have hd (u : ℝ) : lowFrequencyAmplitudeZeroResponseDensity ell A σ 0
      (fun u => g (exteriorRayPoint A 0 σ u)) u=
        lowFrequencyAmplitudeZeroContourDensity ell (A:ℂ) g (exteriorRayPoint A 0 σ u) := by
    simp only [lowFrequencyAmplitudeZeroResponseDensity,lowFrequencyAmplitudeZeroContourDensity,hzero]
  have hi : IntegrableOn (fun u : ℝ => lowFrequencyAmplitudeZeroContourDensity ell (A:ℂ) g
      (exteriorRayPoint A 0 σ u)) (Ioi 0) := by
    apply hs.1.congr
    exact Eventually.of_forall hd
  have hp (u : ℝ) (_hu : u∈Ici (0:ℝ)) :
      HasDerivAt (fun u : ℝ => lowFrequencyAmplitudeZeroContourPrimitive ell (A:ℂ) g (exteriorRayPoint A 0 σ u))
        (speed σ*lowFrequencyAmplitudeZeroContourDensity ell (A:ℂ) g (exteriorRayPoint A 0 σ u)) u :=
    low_frequency_amplitude_vertical_comp_derivative A σ u
      (low_frequency_amplitude_zero_contour_primitive_derivative ell hell (A:ℂ) hg
        (by simpa [exterior_ray_re] using hAp))
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hp (hi.const_mul (speed σ))
    (low_frequency_amplitude_zero_contour_ray_limit ell hell (show 0<(A:ℂ).re from hAp) hδ hA hσ hg hb)
  rw [integral_const_mul,hzero] at he
  have hcoef : (speed σ/lowFrequencyAmplitudeZeroResponseM ell (A:ℂ))*
      (∫ u in Ioi (0:ℝ),lowFrequencyAmplitudeZeroContourDensity ell (A:ℂ) g (exteriorRayPoint A 0 σ u))=
        (lowFrequencyAmplitudeZeroContourInfinity ell (A:ℂ) g-
          lowFrequencyAmplitudeZeroContourPrimitive ell (A:ℂ) g (A:ℂ))/
            lowFrequencyAmplitudeZeroResponseM ell (A:ℂ) := by
    calc
      _ = (speed σ*(∫ u in Ioi (0:ℝ),lowFrequencyAmplitudeZeroContourDensity ell (A:ℂ) g
          (exteriorRayPoint A 0 σ u)))/lowFrequencyAmplitudeZeroResponseM ell (A:ℂ) := by ring
      _ = _ := by rw [he]
  simpa only [hd,hzero,hcoef] using hs.2

/-- No independent bank-response premise: both actual zero inverses
on the restrictions of ONE holomorphic log-growing seed agree. -/
theorem low_frequency_amplitude_actual_zero_contour_both_rays (ell : ℕ) (hell : 2≤ell)
    {δ A : ℝ} (hδ : 0<δ) (hA : δ≤A) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A 1 (fun u => g (exteriorRayPoint A 0 1 u)) 0=
      lowFrequencyAmplitudeActualNIAInverse ell 0 A (-1) (fun u => g (exteriorRayPoint A 0 (-1) u)) 0 := by
  rw [low_frequency_amplitude_actual_zero_contour_response ell hell hδ hA (Or.inl rfl) hg hb,
    low_frequency_amplitude_actual_zero_contour_response ell hell hδ hA (Or.inr rfl) hg hb]

theorem low_frequency_amplitude_actual_zero_contour_clamped_both_rays (ell : ℕ) (hell : 2≤ell)
    {δ A : ℝ} (hδ : 0<δ) (hA : δ≤A) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A 1 (fun u => g (exteriorRayPoint A 0 1 (max u 0))) 0=
      lowFrequencyAmplitudeActualNIAInverse ell 0 A (-1) (fun u => g (exteriorRayPoint A 0 (-1) (max u 0))) 0 := by
  have hAp : 0<A := hδ.trans_le hA
  have hp := low_frequency_amplitude_actual_zero_response_clamp_seed ell hell hAp (Or.inl rfl)
    (fun u => g (exteriorRayPoint A 0 1 u)) (t:=0) (by norm_num)
  have hm := low_frequency_amplitude_actual_zero_response_clamp_seed ell hell hAp (Or.inr rfl)
    (fun u => g (exteriorRayPoint A 0 (-1) u)) (t:=0) (by norm_num)
  exact hp.trans ((low_frequency_amplitude_actual_zero_contour_both_rays ell hell hδ hA hg hb).trans hm.symm)


end RWZ
