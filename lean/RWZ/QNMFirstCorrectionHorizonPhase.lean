import RWZ.QNMFirstCorrectionHorizonModel
import RWZ.HorizonPeriodLeadingDictionary

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonCorrectedShear (ell : ℕ) (R : ℝ) (s : ℂ) :=
  matrix 1 0 (2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*horizonPeriodLeadingMu s) 1
noncomputable def horizonCorrectedPeriodWave (ell : ℕ) (R : ℝ) (s : ℂ) :=
  matrix (horizonPeriodLeadingMu s) 0 (2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))) (horizonPeriodLeadingMu s)⁻¹
noncomputable def horizonCorrectedPeriodPhysical (ell : ℕ) (R : ℝ) (s : ℂ) :=
  (horizonPeriodLeadingFrame s (-(1/(R:ℂ)))).comp
    ((horizonCorrectedPeriodWave ell R s).comp (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))))

theorem horizon_corrected_period_factor (ell : ℕ) (R : ℝ) (s : ℂ) :
    (horizonPeriodLeadingPhase s).comp (horizonCorrectedShear ell R s)=horizonCorrectedPeriodWave ell R s := by
  have hn := horizon_period_leading_mu_ne_zero s
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonCorrectedShear,horizonCorrectedPeriodWave,ContinuousLinearMap.comp_apply,
    horizon_period_leading_phase_apply,matrix_apply,one_mul,zero_mul,add_zero]
  apply Prod.ext
  · rfl
  · dsimp only
    linear_combination (2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*v.1)*(inv_mul_cancel₀ hn)

theorem horizon_long_scaled_point (s : ℂ) {R : ℝ} (hR : R≠0) (δ : ℝ) :
    horizonCriticalScaled s R (δ*R)=
      -s*((-(1/(R:ℂ))+I*(π+δ))-I*π) := by
  rw [horizon_critical_collar_affine]
  unfold besselAffineFrameDiskPoint
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hR]
  ring

theorem horizon_corrected_inner_dictionary (ell : ℕ) {R : ℝ} (hR : 0<R) (δ : ℝ) (s : ℂ) :
    horizonLongModel ell R δ s=
      (horizonPeriodLeadingFrame s (-(1/(R:ℂ))+I*(π+δ))).comp
        ((horizonCorrectedShear ell R s).comp
          (horizonPeriodLeadingInverse s (-(1/(R:ℂ))+I*(π-δ)))) := by
  let Xs := -(1/(R:ℂ))+I*(π-δ)
  let Xe := -(1/(R:ℂ))+I*(π+δ)
  let η := horizonCriticalTransferHalfPhase s
  have hη : η≠0 := Complex.exp_ne_zero _
  have hη2 : η^2=horizonPeriodLeadingMu s := horizon_critical_transfer_half_phase_square s
  have hs : horizonCriticalScaled s R (-δ*R)=-s*(Xs-I*π) := by
    convert horizon_long_scaled_point s hR.ne' (-δ) using 1 <;> dsimp [Xs] <;> push_cast <;> ring
  have he : horizonCriticalScaled s R (δ*R)=-s*(Xe-I*π) := horizon_long_scaled_point s hR.ne' δ
  have ht (v : RadialState) : horizonLongModel ell R δ s (horizonPeriodLeadingFrame s Xs v)=
      horizonPeriodLeadingFrame s Xe (horizonCorrectedShear ell R s v) := by
    rw [horizon_period_leading_frame_to_plane,←hs]
    simp only [horizonLongModel,ContinuousLinearMap.comp_apply,horizon_critical_transfer_J_twice,
      horizon_critical_transfer_plane_inverse]
    rw [he,horizon_period_leading_plane_phase,horizon_corrected_wave_exact]
    apply congrArg (horizonPeriodLeadingFrame s Xe)
    simp only [horizonCorrectedShear,matrix_apply,one_mul,zero_mul,add_zero]
    change (η⁻¹*(η*v.1),η*(2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*(η*v.1)+η⁻¹*v.2))=
      (v.1,2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*horizonPeriodLeadingMu s*v.1+v.2)
    apply Prod.ext <;> dsimp only
    · rw [←mul_assoc,inv_mul_cancel₀ hη,one_mul]
    · calc
        _ = 2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*η^2*v.1+v.2 := by
          rw [mul_add,←mul_assoc η η⁻¹,mul_inv_cancel₀ hη,one_mul]
          ring
        _ = _ := by rw [hη2]
  apply ContinuousLinearMap.ext
  intro v
  have hh := ht (horizonPeriodLeadingInverse s Xs v)
  have hi : horizonPeriodLeadingFrame s Xs (horizonPeriodLeadingInverse s Xs v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) (horizon_period_leading_inverse_right s Xs)
  rw [hi] at hh
  exact hh

theorem horizon_corrected_exact_period (ell : ℕ) {R : ℝ} (hR : 0<R) (δ : ℝ) (s : ℂ) :
    (horizonCriticalOuterLegFree s (π-δ)).comp
      ((horizonLongModel ell R δ s).comp (horizonCriticalOuterLegFree s (π-δ)))=
      horizonCorrectedPeriodPhysical ell R s := by
  let X := -(1/(R:ℂ))
  let d := π-δ
  let Xs := X+I*(π-δ)
  let Xe := X+I*(π+δ)
  have hstart : X+I*(d:ℂ)=Xs := by dsimp [d,Xs];push_cast;ring
  have hend : Xe+I*(d:ℂ)=X+I*(2*π) := by dsimp [Xe,d];push_cast;ring
  have hleft := horizon_period_leading_frame_shift s Xe d
  rw [hend] at hleft
  have hright := horizon_period_leading_free_dictionary s X d
  rw [hstart] at hright
  have hl (v : RadialState) : horizonCriticalOuterLegFree s d (horizonPeriodLeadingFrame s Xe v)=
      horizonPeriodLeadingFrame s (X+I*(2*π)) v := congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) hleft
  have hr (v : RadialState) : horizonCriticalOuterLegFree s d v=
      horizonPeriodLeadingFrame s Xs (horizonPeriodLeadingInverse s X v) :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) hright
  have hi (v : RadialState) : horizonPeriodLeadingInverse s Xs (horizonPeriodLeadingFrame s Xs v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) (horizon_period_leading_inverse_left s Xs)
  have hw (v : RadialState) : horizonPeriodLeadingPhase s (horizonCorrectedShear ell R s v)=
      horizonCorrectedPeriodWave ell R s v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) (horizon_corrected_period_factor ell R s)
  rw [horizon_corrected_inner_dictionary ell hR δ s]
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonCorrectedPeriodPhysical,ContinuousLinearMap.comp_apply]
  change horizonCriticalOuterLegFree s d
    (horizonPeriodLeadingFrame s Xe (horizonCorrectedShear ell R s
      (horizonPeriodLeadingInverse s Xs (horizonCriticalOuterLegFree s d v))))=_
  rw [hr v,hi,hl,horizon_period_leading_frame_period,ContinuousLinearMap.comp_apply,hw]

end RWZ.QNMFirstCorrection
