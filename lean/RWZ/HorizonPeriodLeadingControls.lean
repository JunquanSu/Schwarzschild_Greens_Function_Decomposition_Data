import RWZ.HorizonPeriodLeading

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_period_leading_control_physical_det (s X : ℂ) :
    let u := horizonPeriodLeadingFrame s X (1,0)
    let v := horizonPeriodLeadingFrame s X (0,1)
    u.1*v.2-u.2*v.1 = -2 := by
  simp only [horizon_period_leading_frame_apply,Prod.fst,Prod.snd,
    mul_one,mul_zero,add_zero,zero_add,sub_zero,zero_sub]
  linear_combination -2*(horizon_period_leading_exp_cancel s X)

theorem horizon_period_leading_control_physical_e1 (R : ℝ) :
    horizonPeriodLeadingInverse 0 (-(1/(R:ℂ))) (1,0)=((1/2:ℂ),1/2) := by
  norm_num [horizon_period_leading_inverse_apply]

theorem horizon_period_leading_control_e1_not_wave (R : ℝ) :
    horizonPeriodLeadingInverse 0 (-(1/(R:ℂ))) (1,0)≠((1:ℂ),0) := by
  rw [horizon_period_leading_control_physical_e1]
  norm_num

theorem horizon_period_leading_control_physical_model (R : ℝ) :
    horizonPeriodLeadingPhysical 0 R (1,0)=((1+Complex.I:ℂ),-Complex.I) := by
  norm_num [horizonPeriodLeadingPhysical,ContinuousLinearMap.comp_apply,
    horizon_period_leading_frame_apply,horizon_period_leading_inverse_apply,
    horizon_period_leading_wave_apply,horizonPeriodLeadingMu]
  constructor <;> ring

theorem horizon_period_leading_control_model_not_wave (R : ℝ) :
    horizonPeriodLeadingPhysical 0 R≠horizonPeriodLeadingWave 0 := by
  intro he
  have h := congrArg (fun P : RadialState →L[ℂ] RadialState => P (1,0)) he
  change horizonPeriodLeadingPhysical 0 R (1,0)=horizonPeriodLeadingWave 0 (1,0) at h
  rw [horizon_period_leading_control_physical_model] at h
  have hs := congrArg (fun v : RadialState => v.2.im) h
  norm_num [horizon_period_leading_wave_apply,horizonPeriodLeadingMu] at hs

theorem horizon_period_leading_control_wrong_shear_sign :
    (horizonPeriodLeadingWave 0 ((1:ℂ),0)).2≠-2*Complex.I := by
  intro he
  have hi := congrArg Complex.im he
  norm_num [horizon_period_leading_wave_apply,horizonPeriodLeadingMu] at hi

theorem horizon_period_leading_control_center (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R →
      ‖horizonMonodromyOperator .axial ell (1/R) (-(R:ℂ))-
        horizonPeriodLeadingPhysical (-(R:ℂ)) R‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_period_leading_actual_operator_error ell hell (a:=0) le_rfl
  exact ⟨R0,C,hR0,hC,fun R hR => hb R hR _ (by simp)⟩

theorem horizon_period_leading_control_both_half_disks (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R →
      ‖horizonPeriodLeadingActualWave ell R (-(R:ℂ)+Complex.I)-
        horizonPeriodLeadingWave (-(R:ℂ)+Complex.I)‖≤C/sqrt R ∧
      ‖horizonPeriodLeadingActualWave ell R (-(R:ℂ)-Complex.I)-
        horizonPeriodLeadingWave (-(R:ℂ)-Complex.I)‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_period_leading_actual_wave_error ell hell (a:=1) zero_le_one
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR
  have hp : ‖(-(R:ℂ)+Complex.I)+(R:ℂ)‖≤1 := by
    rw [show (-(R:ℂ)+Complex.I)+(R:ℂ)=Complex.I by ring,Complex.norm_I]
  have hm : ‖(-(R:ℂ)-Complex.I)+(R:ℂ)‖≤1 := by
    rw [show (-(R:ℂ)-Complex.I)+(R:ℂ)=-Complex.I by ring,norm_neg,Complex.norm_I]
  exact ⟨hb R hR _ hp,hb R hR _ hm⟩

end RWZ
