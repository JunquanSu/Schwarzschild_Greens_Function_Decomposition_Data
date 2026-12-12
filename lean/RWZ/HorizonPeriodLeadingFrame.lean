import RWZ.HorizonCriticalOuterLegs

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Maps wave coefficients to the physical state (u,u_X/s), determinant -2. -/
noncomputable def horizonPeriodLeadingFrame (s X : ℂ) : RadialState →L[ℂ] RadialState :=
  let a := Complex.exp (s*X)
  let b := Complex.exp (-s*X)
  (a • ContinuousLinearMap.fst ℂ ℂ ℂ+b • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (a • ContinuousLinearMap.fst ℂ ℂ ℂ-b • ContinuousLinearMap.snd ℂ ℂ ℂ)

noncomputable def horizonPeriodLeadingInverse (s X : ℂ) : RadialState →L[ℂ] RadialState :=
  ((Complex.exp (-s*X)/2) •
    (ContinuousLinearMap.fst ℂ ℂ ℂ+ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    ((Complex.exp (s*X)/2) •
      (ContinuousLinearMap.fst ℂ ℂ ℂ-ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem horizon_period_leading_frame_apply (s X : ℂ) (v : RadialState) :
    horizonPeriodLeadingFrame s X v =
      (Complex.exp (s*X)*v.1+Complex.exp (-s*X)*v.2,
       Complex.exp (s*X)*v.1-Complex.exp (-s*X)*v.2) := by
  simp [horizonPeriodLeadingFrame]

theorem horizon_period_leading_inverse_apply (s X : ℂ) (v : RadialState) :
    horizonPeriodLeadingInverse s X v =
      (Complex.exp (-s*X)*(v.1+v.2)/2,Complex.exp (s*X)*(v.1-v.2)/2) := by
  simp [horizonPeriodLeadingInverse]
  constructor <;> ring

theorem horizon_period_leading_exp_cancel (s X : ℂ) :
    Complex.exp (s*X)*Complex.exp (-s*X)=1 := by
  rw [←Complex.exp_add]
  convert Complex.exp_zero using 1
  ring

theorem horizon_period_leading_inverse_left (s X : ℂ) :
    (horizonPeriodLeadingInverse s X).comp (horizonPeriodLeadingFrame s X)=
      ContinuousLinearMap.id ℂ RadialState := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    horizon_period_leading_inverse_apply,horizon_period_leading_frame_apply]
  have he := horizon_period_leading_exp_cancel s X
  apply Prod.ext <;> dsimp only
  · linear_combination v.1*he
  · linear_combination v.2*he

theorem horizon_period_leading_inverse_right (s X : ℂ) :
    (horizonPeriodLeadingFrame s X).comp (horizonPeriodLeadingInverse s X)=
      ContinuousLinearMap.id ℂ RadialState := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    horizon_period_leading_inverse_apply,horizon_period_leading_frame_apply]
  have he := horizon_period_leading_exp_cancel s X
  apply Prod.ext <;> dsimp only
  · linear_combination v.1*he
  · linear_combination v.2*he

noncomputable def horizonPeriodLeadingMu (s : ℂ) := Complex.exp (2*Real.pi*Complex.I*s)

/-- A wave-coefficient operator, not a physical state matrix. -/
noncomputable def horizonPeriodLeadingWave (s : ℂ) : RadialState →L[ℂ] RadialState :=
  (horizonPeriodLeadingMu s • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((2*Complex.I) • ContinuousLinearMap.fst ℂ ℂ ℂ+
      (horizonPeriodLeadingMu s)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem horizon_period_leading_wave_apply (s : ℂ) (v : RadialState) :
    horizonPeriodLeadingWave s v =
      (horizonPeriodLeadingMu s*v.1,2*Complex.I*v.1+(horizonPeriodLeadingMu s)⁻¹*v.2) := by
  simp [horizonPeriodLeadingWave]

noncomputable def horizonPeriodLeadingPhysical (s : ℂ) (R : ℝ) :=
  (horizonPeriodLeadingFrame s (-(1/(R:ℂ)))).comp
    ((horizonPeriodLeadingWave s).comp (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))))

end RWZ
