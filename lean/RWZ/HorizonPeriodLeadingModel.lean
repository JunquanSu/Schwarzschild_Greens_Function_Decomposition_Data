import RWZ.HorizonPeriodLeadingBounds

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonPeriodLeadingShear (s : ℂ) : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((2*Complex.I*horizonPeriodLeadingMu s) • ContinuousLinearMap.fst ℂ ℂ ℂ+
      ContinuousLinearMap.snd ℂ ℂ ℂ)

noncomputable def horizonPeriodLeadingPhase (s : ℂ) : RadialState →L[ℂ] RadialState :=
  (horizonPeriodLeadingMu s • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((horizonPeriodLeadingMu s)⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem horizon_period_leading_mu_ne_zero (s : ℂ) : horizonPeriodLeadingMu s≠0 :=
  Complex.exp_ne_zero _

theorem horizon_period_leading_shear_apply (s : ℂ) (v : RadialState) :
    horizonPeriodLeadingShear s v=(v.1,2*Complex.I*horizonPeriodLeadingMu s*v.1+v.2) := by
  simp [horizonPeriodLeadingShear]

theorem horizon_period_leading_phase_apply (s : ℂ) (v : RadialState) :
    horizonPeriodLeadingPhase s v=(horizonPeriodLeadingMu s*v.1,(horizonPeriodLeadingMu s)⁻¹*v.2) := by
  simp [horizonPeriodLeadingPhase]

theorem horizon_period_leading_wave_factor (s : ℂ) :
    (horizonPeriodLeadingPhase s).comp (horizonPeriodLeadingShear s)=horizonPeriodLeadingWave s := by
  have hn := horizon_period_leading_mu_ne_zero s
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,horizon_period_leading_shear_apply,
    horizon_period_leading_phase_apply,horizon_period_leading_wave_apply]
  apply Prod.ext
  · rfl
  · dsimp only
    linear_combination (2*Complex.I*v.1)*(inv_mul_cancel₀ hn)

theorem horizon_period_leading_frame_period (s X : ℂ) :
    horizonPeriodLeadingFrame s (X+Complex.I*(2*Real.pi))=
      (horizonPeriodLeadingFrame s X).comp (horizonPeriodLeadingPhase s) := by
  have hp : Complex.exp (s*(X+Complex.I*(2*Real.pi)))=
      Complex.exp (s*X)*horizonPeriodLeadingMu s := by
    unfold horizonPeriodLeadingMu
    rw [←Complex.exp_add]
    congr 1
    ring
  have hm : Complex.exp (-s*(X+Complex.I*(2*Real.pi)))=
      Complex.exp (-s*X)*(horizonPeriodLeadingMu s)⁻¹ := by
    unfold horizonPeriodLeadingMu
    rw [←Complex.exp_neg,←Complex.exp_add]
    congr 1
    ring
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,horizon_period_leading_frame_apply,
    horizon_period_leading_phase_apply,hp,hm]
  apply Prod.ext <;> dsimp only <;> ring

/-- An auxiliary leading inner expression. It acquires physical meaning
only after the independently proved actual endpoint dictionary is consumed. -/
noncomputable def horizonPeriodLeadingInner (s : ℂ) (R : ℝ) :=
  (horizonPeriodLeadingFrame s (-(1/(R:ℂ))+Complex.I*(Real.pi+1/sqrt R))).comp
    ((horizonPeriodLeadingShear s).comp
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ))+Complex.I*(Real.pi-1/sqrt R))))

theorem horizon_period_leading_exact_model (s : ℂ) (R : ℝ) :
    (horizonCriticalOuterLegFree s (Real.pi-1/sqrt R)).comp
      ((horizonPeriodLeadingInner s R).comp
        (horizonCriticalOuterLegFree s (Real.pi-1/sqrt R))) =
      horizonPeriodLeadingPhysical s R := by
  let X := -(1/(R:ℂ))
  let d := Real.pi-1/sqrt R
  have hstart : X+Complex.I*(d:ℂ)=X+Complex.I*(Real.pi-1/sqrt R) := by
    dsimp [d]; push_cast; rfl
  have hend : (X+Complex.I*(Real.pi+1/sqrt R))+Complex.I*(d:ℂ)=
      X+Complex.I*(2*Real.pi) := by
    dsimp [d]; push_cast; ring
  have hleft := horizon_period_leading_frame_shift s (X+Complex.I*(Real.pi+1/sqrt R)) d
  rw [hend] at hleft
  have hright := horizon_period_leading_free_dictionary s X d
  rw [hstart] at hright
  have hl (v : RadialState) : horizonCriticalOuterLegFree s d
      (horizonPeriodLeadingFrame s (X+Complex.I*(Real.pi+1/sqrt R)) v)=
      horizonPeriodLeadingFrame s (X+Complex.I*(2*Real.pi)) v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v) hleft
  have hr (v : RadialState) : horizonCriticalOuterLegFree s d v=
      horizonPeriodLeadingFrame s (X+Complex.I*(Real.pi-1/sqrt R))
        (horizonPeriodLeadingInverse s X v) :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v) hright
  have hi (v : RadialState) : horizonPeriodLeadingInverse s (X+Complex.I*(Real.pi-1/sqrt R))
      (horizonPeriodLeadingFrame s (X+Complex.I*(Real.pi-1/sqrt R)) v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v)
      (horizon_period_leading_inverse_left s _)
  have hw (v : RadialState) : horizonPeriodLeadingPhase s (horizonPeriodLeadingShear s v)=
      horizonPeriodLeadingWave s v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v) (horizon_period_leading_wave_factor s)
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonPeriodLeadingInner,horizonPeriodLeadingPhysical,ContinuousLinearMap.comp_apply]
  rw [hr v,hi,hl,horizon_period_leading_frame_period,ContinuousLinearMap.comp_apply,hw]

end RWZ
