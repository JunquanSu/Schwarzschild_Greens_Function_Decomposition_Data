import RWZ.ExteriorParityControls
import RWZ.RightPIAStrengthConvergence

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex MeasureTheory
open scoped Topology

noncomputable def piaNormalizedUp (p : Parity) (ell : ℕ) (ν X : ℝ) : ℂ :=
  Complex.exp ((ν:ℂ)*(X:ℂ))*value p ell 1 (ν:ℂ) X

theorem pia_endpoint_actual_envelope (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X : ℝ} (hν : 0<ν) (hX : 0<X) :
    piaNormalizedUp p ell ν X=
      complexHorizonEnvelope (reflectedPotential (physicalPotential p ell)) (ν:ℂ) (-X) := by
  have he := (physical_up_state p ell hell (σ:=1) (s:=(ν:ℂ)) (Or.inl rfl) hν
    (by rw [real_parameter_damping]) hX).1
  unfold piaNormalizedUp
  rw [he]
  change Complex.exp ((ν:ℂ)*(X:ℂ))*
    complexHorizonIN (reflectedPotential (physicalPotential p ell)) (ν:ℂ) (-X)=_
  unfold complexHorizonIN
  rw [←mul_assoc,←Complex.exp_add]
  have hz : (ν:ℂ)*(X:ℂ)+(ν:ℂ)*(-X:ℝ)=0 := by push_cast; ring
  rw [hz,Complex.exp_zero,one_mul]

theorem pia_endpoint_up_unit_error (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X : ℝ} (hν : 1≤ν) (hX : 0<X) :
    ‖piaNormalizedUp p ell ν X-1‖≤
      (Real.exp (potentialMass (physicalPotential p ell))*potentialMass (physicalPotential p ell))/ν := by
  have hνp : 0<ν := lt_of_lt_of_le zero_lt_one hν
  have hs : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hνp.ne'
  have hp := physical_potential_properties p ell hell
  let V := reflectedPotential (physicalPotential p ell)
  have hV : Integrable V := reflectedPotential_integrable hp.2.1
  have hVc : Continuous V := hp.1.comp continuous_neg
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg (fun t=>abs_nonneg _)
  have hmass := Volt.partialMass_le hV (-X)
  have he := Volt.envelope_error (s:=(ν:ℂ)) hνp.le hs hV hVc (-X)
  rw [reflectedPotential_mass] at hmass he
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp] at he
  have hm : potentialMass (physicalPotential p ell)/ν≤potentialMass (physicalPotential p ell) :=
    div_le_self hQ hν
  have hcoef : Real.exp (potentialMass (physicalPotential p ell)/ν)/ν≤
      Real.exp (potentialMass (physicalPotential p ell))/ν :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hm) hνp.le
  rw [pia_endpoint_actual_envelope p ell hell hνp hX]
  exact he.trans ((mul_le_mul hcoef hmass (Volt.partialMass_nonneg V (-X))
    (by positivity)).trans_eq (by ring))

theorem pia_endpoint_up_normalized_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X : ℝ} (hν : 1≤ν) (hX : 0<X) :
    ‖piaNormalizedUp p ell ν X‖≤Real.exp (potentialMass (physicalPotential p ell)) := by
  have hνp : 0<ν := lt_of_lt_of_le zero_lt_one hν
  have hs : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hνp.ne'
  have hp := physical_potential_properties p ell hell
  have he := Volt.envelope_uniform_bound (s:=(ν:ℂ)) hνp.le hs
    (reflectedPotential_integrable hp.2.1) (hp.1.comp continuous_neg) (-X)
  rw [reflectedPotential_mass] at he
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp] at he
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg (fun t=>abs_nonneg _)
  rw [pia_endpoint_actual_envelope p ell hell hνp hX]
  exact he.trans (Real.exp_le_exp.mpr (div_le_self hQ hν))

end RWZ.RightJost
