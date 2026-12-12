import RWZ.QNMFirstCorrectionHorizonPeriod
import RWZ.HorizonPeriodLeadingWave

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

theorem corrected_period_model_conjugate (ell : ℕ) (R : ℝ) (s : ℂ) :
    (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))).comp
      ((horizonCorrectedPeriodPhysical ell R s).comp (horizonPeriodLeadingFrame s (-(1/(R:ℂ)))))=
      horizonCorrectedPeriodWave ell R s := by
  let X := -(1/(R:ℂ))
  have hi (v : RadialState) : horizonPeriodLeadingInverse s X (horizonPeriodLeadingFrame s X v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) (horizon_period_leading_inverse_left s X)
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonCorrectedPeriodPhysical,ContinuousLinearMap.comp_apply]
  rw [hi,hi]

theorem corrected_period_wave_difference (ell : ℕ) (R : ℝ) (s : ℂ) :
    horizonPeriodLeadingActualWave ell R s-horizonCorrectedPeriodWave ell R s=
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))).comp
        ((horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s).comp
          (horizonPeriodLeadingFrame s (-(1/(R:ℂ))))) := by
  rw [←corrected_period_model_conjugate ell R s]
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonPeriodLeadingActualWave,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,map_sub]

/-- The SAME actual positive-period matrix in physical real-anchor wave
coordinates. Its explicit off-diagonal is 2i(1-alpha/sqrtR). Whole fixed
frequency disks, including lattice points; no target error premise. -/
theorem actual_period_wave_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖horizonPeriodLeadingActualWave ell R s-horizonCorrectedPeriodWave ell R s‖≤C/R := by
  obtain ⟨Rp,C,hRp,hC,hb⟩ := actual_period_physical_first ell hell ha
  refine ⟨max Rp (horizonCriticalOuterLegCutoff a),2*(Real.exp 2)^2*C,
    hRp.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRpR : Rp≤R := (le_max_left _ _).trans hR
  have hRo : horizonCriticalOuterLegCutoff a≤R := (le_max_right _ _).trans hR
  have hRpos : 0<R := hRp.trans_le hRpR
  obtain ⟨hF,hI⟩ := horizon_period_leading_anchor_conditioning ha hRo hs
  rw [corrected_period_wave_difference]
  have hm := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb R hRpR s hs) hF (norm_nonneg _) (by positivity : 0≤C/R))
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hI hm (norm_nonneg _) (Real.exp_pos _).le)).trans_eq (by ring)

end RWZ.QNMFirstCorrection
