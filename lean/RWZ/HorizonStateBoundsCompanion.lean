import RWZ.HorizonFloquet
import RWZ.PhysicalUpperKernel

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_state_bounds_expansion_potential (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (horizonArcExpansion p ell hell).V = physicalPotential p ell := by
  cases p <;> rfl

theorem horizon_state_bounds_expansion_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Integrable (horizonArcExpansion p ell hell).V := by
  rw [horizon_state_bounds_expansion_potential]
  exact (physical_potential_properties p ell hell).2.1

/-- The error is derived from the actual UHP Volterra construction. -/
theorem horizon_state_bounds_uhp_envelope (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : 0 < s.re) (hlarge : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    ‖complexHorizonEnvelope d.V s X-1‖ ≤ (1/3:ℝ) := by
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hs0 : s ≠ 0 := (positive_parameter_nonresonant s hs).1
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hsmall : potentialMass d.V < ‖s‖ := by linarith
  have he := complex_horizon_envelope_error hs.le hs0 hVi hsmall X
  have hid : ((1-potentialMass d.V/‖s‖)⁻¹/‖s‖)*potentialMass d.V =
      potentialMass d.V/(‖s‖-potentialMass d.V) := by
    field_simp [hR.ne',(sub_pos.mpr hsmall).ne']
    <;> ring
  rw [hid] at he
  apply he.trans
  apply (div_le_iff₀ (sub_pos.mpr hsmall)).mpr
  linarith

/-- Actual UHP companion value at the moving collar. The canonical=IN
identity is proved for the actual construction; no unit-value estimate is
assumed at this finite point. -/
theorem horizon_state_bounds_companion_value (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : s.re < 0) (hlarge : 4*potentialMass d.V ≤ ‖s‖) :
    Real.exp (-1)/2 ≤ ‖canonicalHorizon d (-s) (-1/‖s‖)‖ := by
  have hm : 0 < (-s).re := by simpa using neg_pos.mpr hs
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have he := horizon_state_bounds_uhp_envelope d hVi (-s) hm (by simpa using hlarge) (-1/‖s‖)
  have hnorm := norm_sub_norm_le (1:ℂ) (complexHorizonEnvelope d.V (-s) (-1/‖s‖))
  rw [norm_sub_rev] at hnorm
  norm_num only [norm_one] at hnorm
  have hhalf : (1/2:ℝ) ≤ ‖complexHorizonEnvelope d.V (-s) (-1/‖s‖)‖ := by linarith
  have hex : Real.exp (-1) ≤ ‖Complex.exp ((-s)*((-1/‖s‖:ℝ):ℂ))‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hb := (abs_le.mp (Complex.abs_re_le_norm s)).1
    have hr : -1 ≤ s.re/‖s‖ := (le_div_iff₀ hR).mpr (by simpa using hb)
    have hid : ((-s)*((-1/‖s‖:ℝ):ℂ)).re = s.re/‖s‖ := by
      simp [Complex.mul_re]
      ring
    rw [hid]
    exact hr
  rw [upper_kernel_canonical_eq d hVi (-s) hm,complexHorizonIN,norm_mul]
  nlinarith [Real.exp_pos (-1),norm_nonneg (Complex.exp ((-s)*((-1/‖s‖:ℝ):ℂ)))]

theorem horizon_state_bounds_companion_norm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : s.re < 0) (hlarge : 4*potentialMass (physicalPotential p ell) ≤ ‖s‖) :
    Real.exp (-1)/2 ≤ ‖horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)‖ := by
  have he := horizon_state_bounds_companion_value (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) s hs
    (by simpa only [horizon_state_bounds_expansion_potential] using hlarge)
  exact he.trans (norm_fst_le (horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)))

end RWZ
