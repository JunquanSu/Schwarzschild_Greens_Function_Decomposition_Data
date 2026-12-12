import RWZ.HorizonLeftReflectionEnvelope

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_left_direct_diagonal_identity (d : PhysicalHorizonExpansion) (s : ℂ) (A : ℝ) :
    horizonDirectSplit d s A A-freeKernel (Complex.I*s) A A =
      (horizonLeftINEnvelope d s A*(Complex.exp (s*(A:ℂ))*canonicalHorizon d (-s) A)-1)/(-2*s) := by
  have he : horizonLeftINEnvelope d s A*(Complex.exp (s*(A:ℂ))*canonicalHorizon d (-s) A) =
      canonicalHorizon d s A*canonicalHorizon d (-s) A := by
    unfold horizonLeftINEnvelope
    calc
      _ = (Complex.exp (-s*(A:ℂ))*Complex.exp (s*(A:ℂ)))*
          (canonicalHorizon d s A*canonicalHorizon d (-s) A) := by ring
      _ = _ := by rw [←Complex.exp_add]; simp
  rw [he,horizonDirectSplit,GreenKernel.freeKernel_i]
  simp only [min_self,max_self,sub_self,abs_zero,Complex.ofReal_zero,mul_zero,neg_zero,
    Complex.exp_zero,←sub_div]

theorem horizon_left_direct_diagonal_error (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass d.V ≤ ‖s‖) :
    ‖horizonDirectSplit d s A A-freeKernel (Complex.I*s) A A‖ ≤
      (4*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2 := by
  let B := Complex.exp (s*(A:ℂ))*canonicalHorizon d (-s) A
  let E := horizonOutUniformError W A
  have hR : 0 < ‖s‖ := by rw [hs]; positivity
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hE : 0 ≤ E := horizon_out_uniform_error_nonnegative W A
  have hER : E ≤ ‖s‖ := (le_max_right _ _).trans hlarge
  have hB : ‖B-1‖ ≤ E/‖s‖ :=
    (horizon_canonical_out_uniform_left d W hW hdw A hA n hs hlarge A le_rfl).1
  have hBn : ‖B‖ ≤ 2 := by
    have ht := norm_sub_norm_le B (1:ℂ)
    rw [norm_one] at ht
    have hh : E/‖s‖ ≤ 1 := (div_le_one hR).mpr hER
    linarith
  have hI := horizon_left_in_envelope_error d hVi hsp hQlarge A
  have hp : ‖horizonLeftINEnvelope d s A*B-1‖ ≤ (4*potentialMass d.V+E)/‖s‖ := by
    calc
      _ = ‖(horizonLeftINEnvelope d s A-1)*B+(B-1)‖ := by congr 1; ring
      _ ≤ ‖horizonLeftINEnvelope d s A-1‖*‖B‖+‖B-1‖ := by
        simpa only [norm_mul] using norm_add_le ((horizonLeftINEnvelope d s A-1)*B) (B-1)
      _ ≤ (2*potentialMass d.V/‖s‖)*2+E/‖s‖ :=
        add_le_add (mul_le_mul hI hBn (norm_nonneg _) (by positivity)) hB
      _ = _ := by ring
  rw [horizon_left_direct_diagonal_identity,norm_div]
  have hden : ‖(-2:ℂ)*s‖ = 2*‖s‖ := by simp [norm_mul]
  rw [hden]
  apply (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 2*‖s‖)).trans
  calc
    _ ≤ ((4*potentialMass d.V+E)/‖s‖)/‖s‖ :=
      div_le_div_of_nonneg_left (by positivity) hR (by linarith)
    _ = _ := by rw [div_div,pow_two]

theorem horizon_left_full_diagonal_error (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hsp : 0 < s.re) (hQlarge : 4*potentialMass d.V ≤ ‖s‖) (A : ℝ) :
    ‖upperUnitJostGreen hVi d.continuous (Complex.I*s) A A-freeKernel (Complex.I*s) A A‖ ≤
      potentialMass d.V/‖s‖^2 := by
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simp [h] at hsp)
  have hsmall := horizon_left_mass_domain d.V hsp hQlarge
  have hi : 0 < (Complex.I*s).im := by simpa using hsp
  have hn : ‖Complex.I*s‖ = ‖s‖ := by simp [norm_mul]
  rw [upper_unit_jost_green_eq_born hVi d.continuous hi (by rwa [hn])]
  have hb := born_remainder_bound hi.le hVi (show potentialMass d.V < 2*‖Complex.I*s‖ by rw [hn]; linarith) A A
  simp only [sub_self,abs_zero,mul_zero,neg_zero,Real.exp_zero,one_mul,hn] at hb
  apply hb.trans
  apply div_le_div_of_nonneg_left hQ (pow_pos hR 2)
  nlinarith

/-- This is the actual connection-defined reflected diagonal. Its estimate
is inferred from independently constructed full/direct kernels, rather than
provided as a WKB premise or built into its definition. -/
theorem horizon_left_reflected_diagonal_error (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass d.V ≤ ‖s‖) :
    ‖horizonUpperReflectedSplit d s A A‖ ≤
      (5*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2 := by
  have hms : HorizonNonresonant (-s) := by
    intro m hm
    simpa only [mul_neg,sub_eq_add_neg] using horizon_out_circle_nonresonant n hs m
  rw [horizon_upper_reflected_eq_full_sub_direct d hVi
    ⟨hsp,horizon_left_mass_domain d.V hsp hQlarge⟩ hms]
  calc
    _ = ‖(upperUnitJostGreen hVi d.continuous (Complex.I*s) A A-freeKernel (Complex.I*s) A A)-
        (horizonDirectSplit d s A A-freeKernel (Complex.I*s) A A)‖ := by congr 1; ring
    _ ≤ ‖upperUnitJostGreen hVi d.continuous (Complex.I*s) A A-freeKernel (Complex.I*s) A A‖+
        ‖horizonDirectSplit d s A A-freeKernel (Complex.I*s) A A‖ := norm_sub_le _ _
    _ ≤ potentialMass d.V/‖s‖^2+(4*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2 :=
      add_le_add (horizon_left_full_diagonal_error d hVi hsp hQlarge A)
        (horizon_left_direct_diagonal_error d W hW hdw hVi A hA n hs hsp hlarge hQlarge)
    _ = _ := by ring

end RWZ
