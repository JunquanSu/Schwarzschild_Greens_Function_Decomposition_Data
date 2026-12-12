import RWZ.HorizonCriticalTransferGeometry

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Actual shifted Peano generator; the period transition is never defined
from a comparison basis or a prescribed asymptotic matrix. -/
noncomputable def horizonCriticalTransferGenerator (ell : ℕ) (R : ℝ) (s : ℂ) (u : ℝ) :
    RadialState →L[ℂ] RadialState :=
  horizonMonodromyGenerator (Complex.I*s) (horizonMonodromyPerturbation .axial ell (1/R) s)
    (horizonCriticalTransferStart R+u)
noncomputable def horizonCriticalTransferFlow (ell : ℕ) (R : ℝ) (s : ℂ) (u : ℝ) :
    RadialState →L[ℂ] RadialState := propagationSeries (horizonCriticalTransferGenerator ell R s) u
noncomputable def horizonCriticalInnerOperator (ell : ℕ) (R : ℝ) (s : ℂ) :
    RadialState →L[ℂ] RadialState :=
  horizonCriticalTransferFlow ell R s (horizonCriticalTransferEnd R-horizonCriticalTransferStart R)
noncomputable def horizonCriticalTransferPeriodState (ell : ℕ) (R : ℝ) (s : ℂ)
    (v : RadialState) (t : ℝ) : RadialState :=
  horizonCriticalTransferFlow ell R s (horizonCriticalTransferTime R t) v
noncomputable def horizonCriticalTransferLeftState (ell : ℕ) (R : ℝ) (s : ℂ)
    (v : RadialState) (t : ℝ) : RadialState :=
  horizonCriticalTransferJ (horizonCriticalTransferPeriodState ell R s v t)
noncomputable def horizonCriticalTransferWeight (ell : ℕ) (R : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  besselAffineFrameDiskTangent s R*horizonCriticalPotential ell (horizonCriticalCollarPoint R t)/s^2

theorem horizon_critical_transfer_generator_continuous (ell : ℕ) (hell : 2≤ell)
    {R : ℝ} (hR : 0<R) (s : ℂ) : Continuous (horizonCriticalTransferGenerator ell R s) :=
  (horizon_monodromy_generator_continuous (Complex.I*s)
    (horizon_monodromy_perturbation_continuous .axial ell hell (1/R) (one_div_pos.mpr hR) s)).comp
      (continuous_const.add continuous_id)

theorem horizon_critical_transfer_weight_continuous (ell : ℕ) {R : ℝ} (hR : 0<R) (s : ℂ) :
    Continuous (horizonCriticalTransferWeight ell R s) := by
  unfold horizonCriticalTransferWeight
  exact (continuous_const.mul (horizon_critical_collar_potential_continuous ell hR)).div_const _

theorem horizon_critical_transfer_actual_rows (ell : ℕ) (hell : 2≤ell)
    {R : ℝ} (hR : 0<R) (s : ℂ) (hs : s ≠ 0) (v : RadialState) (t : ℝ) :
    HasDerivAt (horizonCriticalTransferLeftState ell R s v)
      (besselAffineFrameDiskTangent s R*(horizonCriticalTransferLeftState ell R s v t).2,
       besselAffineFrameDiskTangent s R*(horizonCriticalTransferLeftState ell R s v t).1+
         horizonCriticalTransferWeight ell R s t*(horizonCriticalTransferLeftState ell R s v t).1) t := by
  have hd := (propagation_action_derivative (horizon_critical_transfer_generator_continuous ell hell hR s) v
    (horizonCriticalTransferTime R t)).scomp t (horizon_critical_transfer_time_derivative R t)
  have hj := (horizonCriticalTransferJ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  convert hj using 1
  simp only [horizonCriticalTransferLeftState,horizonCriticalTransferPeriodState,horizonCriticalTransferFlow,
    horizonCriticalTransferGenerator,horizon_monodromy_generator_apply,horizon_critical_transfer_J_apply,
    horizon_critical_transfer_theta_dictionary,horizonMonodromyPerturbation,
    horizon_critical_transfer_potential_dictionary,horizonCriticalTransferWeight,besselAffineFrameDiskTangent,
    Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only
  <;> field_simp [hs,Complex.ofReal_ne_zero.mpr hR.ne']
  <;> simp only [horizon_critical_transfer_J_apply,Prod.fst,Prod.snd]
  <;> field_simp [hs,Complex.ofReal_ne_zero.mpr hR.ne']
  <;> ring

theorem horizon_critical_transfer_left_initial (ell : ℕ) {R : ℝ} (hR : 0<R) (s : ℂ) (v : RadialState) :
    horizonCriticalTransferLeftState ell R s v (-sqrt R)=horizonCriticalTransferJ v := by
  simp [horizonCriticalTransferLeftState,horizonCriticalTransferPeriodState,
    horizonCriticalTransferFlow,horizon_critical_transfer_start_time hR,propagation_series_initial]

end RWZ
