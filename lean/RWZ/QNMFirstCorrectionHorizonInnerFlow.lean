import RWZ.QNMFirstCorrectionHorizonCritical
import RWZ.QNMFirstCorrectionHorizonOuterOperator
import RWZ.QNMFirstCorrectionLongUnits

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- The original physical Peano flow over the fixed-gap inner interval.
It is NOT defined from the Bessel approximation or a target matrix. -/
noncomputable def horizonLongInner (ell : ℕ) (R δ : ℝ) (s : ℂ) :=
  horizonCriticalOuterLegFlow .axial ell (1/R) (π-δ) s (2*δ)
noncomputable def horizonLongTime (R δ t : ℝ) : ℝ := δ+t/R
noncomputable def horizonLongLeftState (ell : ℕ) (R δ : ℝ) (s : ℂ)
    (v : RadialState) (t : ℝ) : RadialState :=
  horizonCriticalTransferJ (horizonCriticalOuterLegFlow .axial ell (1/R) (π-δ) s (horizonLongTime R δ t) v)

theorem horizon_long_time_derivative (R δ t : ℝ) :
    HasDerivAt (horizonLongTime R δ) (1/R) t := by
  simpa only [horizonLongTime] using ((hasDerivAt_id t).div_const R).const_add δ

theorem horizon_long_theta (R δ t : ℝ) :
    π-δ+horizonLongTime R δ t=horizonCriticalTransferTheta R t := by
  unfold horizonLongTime horizonCriticalTransferTheta
  ring

theorem horizon_long_left_rows (ell : ℕ) (hell : 2≤ell) {R : ℝ} (hR : 0<R)
    (δ : ℝ) (s : ℂ) (hs : s≠0) (v : RadialState) (t : ℝ) :
    HasDerivAt (horizonLongLeftState ell R δ s v)
      (besselAffineFrameDiskTangent s R*(horizonLongLeftState ell R δ s v t).2,
       besselAffineFrameDiskTangent s R*(horizonLongLeftState ell R δ s v t).1+
         horizonCriticalTransferWeight ell R s t*(horizonLongLeftState ell R δ s v t).1) t := by
  have hd := (horizon_critical_outer_leg_actual_ode .axial ell hell (one_div_pos.mpr hR)
    (π-δ) s v (horizonLongTime R δ t)).scomp t (horizon_long_time_derivative R δ t)
  have hj := (horizonCriticalTransferJ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  convert hj using 1
  simp only [horizonLongLeftState,horizon_critical_transfer_J_apply,
    horizonCriticalOuterLegWeight,horizonMonodromyPerturbation,horizon_long_theta,
    horizon_critical_transfer_potential_dictionary,horizonCriticalTransferWeight,besselAffineFrameDiskTangent,
    Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only
  <;> field_simp [hs,Complex.ofReal_ne_zero.mpr hR.ne']
  <;> simp only [horizon_critical_transfer_J_apply,Prod.fst,Prod.snd]
  <;> field_simp [hs,Complex.ofReal_ne_zero.mpr hR.ne']
  <;> ring

theorem horizon_long_left_initial (ell : ℕ) {R : ℝ} (hR : 0<R)
    (δ : ℝ) (s : ℂ) (v : RadialState) :
    horizonLongLeftState ell R δ s v (-δ*R)=horizonCriticalTransferJ v := by
  have ht : horizonLongTime R δ (-δ*R)=0 := by unfold horizonLongTime;field_simp
  change horizonCriticalTransferJ
    (horizonCriticalOuterLegFlow .axial ell (1/R) (π-δ) s (horizonLongTime R δ (-δ*R)) v)=_
  rw [ht,horizon_critical_outer_leg_initial]
  rfl

theorem horizon_long_left_terminal (ell : ℕ) {R : ℝ} (hR : 0<R)
    (δ : ℝ) (s : ℂ) (v : RadialState) :
    horizonLongLeftState ell R δ s v (δ*R)=horizonCriticalTransferJ (horizonLongInner ell R δ s v) := by
  have ht : horizonLongTime R δ (δ*R)=2*δ := by unfold horizonLongTime;field_simp;ring
  simp only [horizonLongLeftState,ht,horizonLongInner]

end RWZ.QNMFirstCorrection
