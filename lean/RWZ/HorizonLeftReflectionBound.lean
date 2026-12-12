import RWZ.HorizonLeftReflectionDiagonal

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Exact rank-one transport for MAIN's actual connection-defined reflected
kernel. The IN envelope at the anchor is proved nonzero below. -/
theorem horizon_left_reflected_normalized_identity (d : PhysicalHorizonExpansion)
    (s : ℂ) (A X Y : ℝ) (ha : horizonLeftINEnvelope d s A ≠ 0) :
    Complex.exp (-s*((X+Y-2*A:ℝ):ℂ))*horizonUpperReflectedSplit d s X Y =
      horizonUpperReflectedSplit d s A A*
        (horizonLeftINEnvelope d s X*horizonLeftINEnvelope d s Y)/
          (horizonLeftINEnvelope d s A)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 ha)).mpr
  have he : Complex.exp (-s*((X+Y-2*A:ℝ):ℂ))*
      (Complex.exp (-s*(A:ℂ))*Complex.exp (-s*(A:ℂ))) =
      Complex.exp (-s*(X:ℂ))*Complex.exp (-s*(Y:ℂ)) := by
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold horizonUpperReflectedSplit horizonConnectedReflectedSplit horizonLeftINEnvelope
  linear_combination
    ((horizonUpConnectionB d s (horizonUpperUP d.V s)/horizonUpConnectionA d s (horizonUpperUP d.V s))*
      canonicalHorizon d s X*canonicalHorizon d s Y*(canonicalHorizon d s A)^2/(-2*s))*he

theorem horizon_left_reflected_normalized_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass d.V ≤ ‖s‖) (X Y : ℝ) :
    ‖Complex.exp (-s*((X+Y-2*A:ℝ):ℂ))*horizonUpperReflectedSplit d s X Y‖ ≤
      16*(5*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2 := by
  have hAenv := horizon_left_in_envelope_norm d hVi hsp hQlarge A
  have hXenv := (horizon_left_in_envelope_norm d hVi hsp hQlarge X).2
  have hYenv := (horizon_left_in_envelope_norm d hVi hsp hQlarge Y).2
  have hane : horizonLeftINEnvelope d s A ≠ 0 := norm_pos_iff.mp (by linarith [hAenv.1])
  have hden : (1/4:ℝ) ≤ ‖horizonLeftINEnvelope d s A‖^2 := by nlinarith [hAenv.1]
  have hnum : ‖horizonLeftINEnvelope d s X‖*‖horizonLeftINEnvelope d s Y‖ ≤ 4 := by
    nlinarith [norm_nonneg (horizonLeftINEnvelope d s X),norm_nonneg (horizonLeftINEnvelope d s Y)]
  have hb := horizon_left_reflected_diagonal_error d W hW hdw hVi A hA n hs hsp hlarge hQlarge
  rw [horizon_left_reflected_normalized_identity d s A X Y hane,norm_div,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (‖horizonUpperReflectedSplit d s A A‖*4)/‖horizonLeftINEnvelope d s A‖^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)) (by positivity)
    _ ≤ (‖horizonUpperReflectedSplit d s A A‖*4)/(1/4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 16*‖horizonUpperReflectedSplit d s A A‖ := by ring
    _ ≤ 16*((5*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2) :=
      mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

/-- Actual physical exponential estimate, at arbitrary source and observer.
It is uniform up to both real-frequency endcaps through Re(s)>0. -/
theorem horizon_left_reflected_exponential_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) {s : ℂ} (n : ℕ)
    (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass d.V ≤ ‖s‖) (X Y : ℝ) :
    ‖horizonUpperReflectedSplit d s X Y‖ ≤
      (16*(5*potentialMass d.V+horizonOutUniformError W A)/‖s‖^2)*
        Real.exp (s.re*(X+Y-2*A)) := by
  have hb := horizon_left_reflected_normalized_bound d W hW hdw hVi A hA n hs hsp hlarge hQlarge X Y
  rw [norm_mul,Complex.norm_exp] at hb
  have hre : (-s*((X+Y-2*A:ℝ):ℂ)).re = -(s.re*(X+Y-2*A)) := by simp [Complex.mul_re]
  rw [hre] at hb
  have ht := mul_le_mul_of_nonneg_left hb (Real.exp_pos (s.re*(X+Y-2*A))).le
  calc
    _ = Real.exp (s.re*(X+Y-2*A))*(Real.exp (-(s.re*(X+Y-2*A)))*
        ‖horizonUpperReflectedSplit d s X Y‖) := by
      rw [←mul_assoc,←Real.exp_add]; simp
    _ ≤ _ := by simpa only [mul_comm] using ht

theorem horizon_rw_left_reflected_bound (L : ℝ) (hL : 6 ≤ L) (A : ℝ) (hA : A < 0)
    {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError (physicalComplexRW L) A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass (physicalRW L) ≤ ‖s‖) (X Y : ℝ) :
    ‖horizonUpperReflectedSplit (physicalRWExpansion L) s X Y‖ ≤
      (16*(5*potentialMass (physicalRW L)+horizonOutUniformError (physicalComplexRW L) A)/‖s‖^2)*
        Real.exp (s.re*(X+Y-2*A)) :=
  horizon_left_reflected_exponential_bound (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) A hA n hs hsp hlarge hQlarge X Y

theorem horizon_zerilli_left_reflected_bound (lam : ℝ) (hlam : 2 ≤ lam) (A : ℝ) (hA : A < 0)
    {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8) (hsp : 0 < s.re)
    (hlarge : max 1 (horizonOutUniformError (physicalComplexZerilli lam) A) ≤ ‖s‖)
    (hQlarge : 4*potentialMass (physicalZerilli lam) ≤ ‖s‖) (X Y : ℝ) :
    ‖horizonUpperReflectedSplit (physicalZerilliExpansion lam hlam) s X Y‖ ≤
      (16*(5*potentialMass (physicalZerilli lam)+horizonOutUniformError (physicalComplexZerilli lam) A)/‖s‖^2)*
        Real.exp (s.re*(X+Y-2*A)) :=
  horizon_left_reflected_exponential_bound (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl (physical_zerilli_integrable hlam) A hA n hs hsp
    hlarge hQlarge X Y

end RWZ
