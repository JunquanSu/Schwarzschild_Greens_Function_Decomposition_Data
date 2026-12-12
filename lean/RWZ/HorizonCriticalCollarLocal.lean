import RWZ.CriticalPotential
import RWZ.LambertClosedPhysical

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonCriticalPoint : ℂ := (Real.pi:ℂ)*Complex.I
noncomputable def horizonCriticalOffset (X : ℂ) : ℂ := X-horizonCriticalPoint
noncomputable def horizonCriticalRho (X : ℂ) : ℂ := physicalComplexRho (-Complex.exp X)
noncomputable def horizonCriticalApproach : Filter ℂ := 𝓝[{X : ℂ | X.re<0}] horizonCriticalPoint
noncomputable def horizonCriticalRadialLog (ρ : ℂ) : ℂ := ρ+Complex.log (1-ρ)

theorem horizon_critical_collar_left : ∀ᶠ X : ℂ in horizonCriticalApproach, X.re<0 := self_mem_nhdsWithin

theorem horizon_critical_collar_source_disk (X : ℂ) (hX : X.re<0) : ‖-Complex.exp X‖<1 := by
  simpa only [norm_neg,Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX

/-- Actual closed/open physical Lambert branch on every left approach,
with no exterior inverse or desired radial limit premise. -/
theorem horizon_critical_collar_rho_zero :
    Tendsto horizonCriticalRho horizonCriticalApproach (𝓝 (0:ℂ)) := by
  have hc : Tendsto (fun X : ℂ => -Complex.exp X) horizonCriticalApproach (𝓝 (1:ℂ)) := by
    have h := ((Complex.continuous_exp.neg).tendsto horizonCriticalPoint).mono_left
      (show horizonCriticalApproach ≤ 𝓝 horizonCriticalPoint from nhdsWithin_le_nhds)
    simpa only [horizonCriticalPoint,Complex.exp_pi_mul_I,neg_neg] using h
  have hd : Tendsto (fun X : ℂ => -Complex.exp X) horizonCriticalApproach
      (𝓝[ball (0:ℂ) 1] (1:ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hc,by
    filter_upwards [horizon_critical_collar_left] with X hX
    simpa only [mem_ball,dist_zero_right] using horizon_critical_collar_source_disk X hX⟩
  exact physical_complex_rho_critical_limit.comp hd

theorem horizon_critical_collar_offset_zero :
    Tendsto horizonCriticalOffset horizonCriticalApproach (𝓝 (0:ℂ)) := by
  have h : Tendsto (fun X : ℂ => X) horizonCriticalApproach (𝓝 horizonCriticalPoint) := nhdsWithin_le_nhds
  simpa only [horizonCriticalOffset,sub_self] using h.sub_const horizonCriticalPoint

theorem horizon_critical_collar_rho_nonzero (X : ℂ) (hX : X.re<0) : horizonCriticalRho X ≠ 0 :=
  physical_complex_rho_ne_zero _ (horizon_critical_collar_source_disk X hX)

theorem horizon_critical_collar_offset_nonzero (X : ℂ) (hX : X.re<0) : horizonCriticalOffset X ≠ 0 := by
  intro he
  have hx : X=horizonCriticalPoint := sub_eq_zero.mp he
  rw [hx] at hX
  simpa [horizonCriticalPoint] using hX

theorem horizon_critical_collar_source_inverse (X : ℂ) (hX : X.re<0) :
    criticalSourceZ (horizonCriticalRho X)=Complex.exp (horizonCriticalOffset X) := by
  have hi := physical_complex_rho_inverse (-Complex.exp X) (horizon_critical_collar_source_disk X hX)
  change criticalSourceZ (horizonCriticalRho X)=_ at hi
  rw [hi]
  simp [horizonCriticalOffset,horizonCriticalPoint,Complex.exp_sub]
  ring

theorem horizon_critical_collar_radial_log_zero :
    Tendsto (fun X => horizonCriticalRadialLog (horizonCriticalRho X)) horizonCriticalApproach (𝓝 (0:ℂ)) := by
  have hOne : Tendsto (fun X => 1-horizonCriticalRho X) horizonCriticalApproach (𝓝 (1:ℂ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℂ))).sub horizon_critical_collar_rho_zero
  have hc : ContinuousAt Complex.log (1:ℂ) :=
    (Complex.hasDerivAt_log (by norm_num [Complex.mem_slitPlane_iff])).continuousAt
  have ht : Tendsto (fun X => Complex.log (1-horizonCriticalRho X)) horizonCriticalApproach (𝓝 (0:ℂ)) := by
    simpa only [Complex.log_one] using hc.tendsto.comp hOne
  simpa only [horizonCriticalRadialLog,zero_add] using horizon_critical_collar_rho_zero.add ht

/-- Principal local Log is fixed by the actual continuous branch and a
checked imaginary strip. Equal exponentials alone would not suffice. -/
theorem horizon_critical_collar_local_log :
    ∀ᶠ X : ℂ in horizonCriticalApproach,
      horizonCriticalRadialLog (horizonCriticalRho X)=horizonCriticalOffset X := by
  filter_upwards [horizon_critical_collar_left,
    horizon_critical_collar_offset_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1),
    horizon_critical_collar_radial_log_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1),
    horizon_critical_collar_rho_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1/8)]
    with X hX hw hl hr
  have hne : (1:ℂ)-horizonCriticalRho X ≠ 0 := by
    intro he
    have hx : horizonCriticalRho X=1 := by linear_combination -he
    rw [hx,norm_one] at hr
    norm_num at hr
  have hex : Complex.exp (horizonCriticalRadialLog (horizonCriticalRho X))=Complex.exp (horizonCriticalOffset X) := by
    unfold horizonCriticalRadialLog
    rw [Complex.exp_add,Complex.exp_log hne]
    have he : Complex.exp (horizonCriticalRho X)*(1-horizonCriticalRho X)=criticalSourceZ (horizonCriticalRho X) := by
      unfold criticalSourceZ; ring
    rw [he,horizon_critical_collar_source_inverse X hX]
  have hp : (1:ℝ)<Real.pi := by linarith [Real.two_le_pi]
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (horizonCriticalRadialLog (horizonCriticalRho X))).trans_lt hl)
  have hw' := abs_lt.mp ((Complex.abs_im_le_norm (horizonCriticalOffset X)).trans_lt hw)
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) hex

def HorizonCriticalLocal (X : ℂ) : Prop :=
  horizonCriticalRho X ≠ 0 ∧ horizonCriticalOffset X ≠ 0 ∧
    ‖horizonCriticalRho X‖≤1/8 ∧ ‖horizonCriticalOffset X‖≤1/8 ∧
    criticalSourceZ (horizonCriticalRho X)=Complex.exp (horizonCriticalOffset X) ∧
    horizonCriticalRadialLog (horizonCriticalRho X)=horizonCriticalOffset X

theorem horizon_critical_collar_local_region :
    ∃ ε : ℝ, 0<ε ∧ ∀ X : ℂ, X.re<0 → ‖X-horizonCriticalPoint‖<ε → HorizonCriticalLocal X := by
  have he : ∀ᶠ X : ℂ in horizonCriticalApproach, HorizonCriticalLocal X := by
    filter_upwards [horizon_critical_collar_left,horizon_critical_collar_local_log,
      horizon_critical_collar_rho_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1/8),
      horizon_critical_collar_offset_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖<1/8)] with X hX hlog hr hw
    exact ⟨horizon_critical_collar_rho_nonzero X hX,horizon_critical_collar_offset_nonzero X hX,
      hr.le,hw.le,horizon_critical_collar_source_inverse X hX,hlog⟩
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨ε,hε,fun X hX hn => hb ⟨by simpa only [mem_ball,dist_eq_norm] using hn,hX⟩⟩

end RWZ
