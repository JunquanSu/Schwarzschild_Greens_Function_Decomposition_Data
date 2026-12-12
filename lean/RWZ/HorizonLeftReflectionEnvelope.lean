import RWZ.HorizonUniformOutPhysicalState
import RWZ.HorizonSplitResidueUpper
import RWZ.PhysicalGreenFront

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLeftINEnvelope (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (-s*(X:ℂ))*canonicalHorizon d s X

theorem horizon_left_in_envelope_eq (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hlarge : potentialMass d.V < ‖s‖) (X : ℝ) :
    horizonLeftINEnvelope d s X = complexHorizonEnvelope d.V s X := by
  rw [horizonLeftINEnvelope,canonical_horizon_volterra d hVi s hs hlarge,complexHorizonIN,
    ←mul_assoc,←Complex.exp_add,show -s*(X:ℂ)+s*(X:ℂ) = 0 by ring,
    Complex.exp_zero,one_mul]

theorem horizon_left_mass_domain (V : ℝ → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hlarge : 4*potentialMass V ≤ ‖s‖) : potentialMass V < ‖s‖ := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg fun x => abs_nonneg _
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simp [h] at hs)
  linarith

private theorem left_envelope_inverse_bound (V : ℝ → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hlarge : 4*potentialMass V ≤ ‖s‖) : (1-potentialMass V/‖s‖)⁻¹ ≤ 2 := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg fun x => abs_nonneg _
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simp [h] at hs)
  have hq : potentialMass V/‖s‖ ≤ 1/4 := (div_le_iff₀ hsn).mpr (by linarith)
  have hh : (1/2:ℝ) ≤ 1-potentialMass V/‖s‖ := by linarith
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hh
  simpa [one_div] using hi

theorem horizon_left_in_envelope_error (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hlarge : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    ‖horizonLeftINEnvelope d s X-1‖ ≤ 2*potentialMass d.V/‖s‖ := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  rw [horizon_left_in_envelope_eq d hVi hs (horizon_left_mass_domain d.V hs hlarge)]
  apply (complex_horizon_envelope_error hs.le hs0 hVi (horizon_left_mass_domain d.V hs hlarge) X).trans
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (left_envelope_inverse_bound d.V hs hlarge) (norm_nonneg s)) hQ
  simpa only [div_mul_eq_mul_div,mul_comm (2:ℝ)] using hh

theorem horizon_left_in_envelope_norm (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hlarge : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    (1/2:ℝ) ≤ ‖horizonLeftINEnvelope d s X‖ ∧ ‖horizonLeftINEnvelope d s X‖ ≤ 2 := by
  have he := horizon_left_in_envelope_error d hVi hs hlarge X
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (by intro h; simp [h] at hs)
  have hq : 2*potentialMass d.V/‖s‖ ≤ 1/2 := (div_le_iff₀ hsn).mpr (by linarith)
  have hl := norm_sub_norm_le (1:ℂ) (horizonLeftINEnvelope d s X)
  have hu := norm_sub_norm_le (horizonLeftINEnvelope d s X) (1:ℂ)
  rw [norm_one,norm_sub_rev] at hl
  rw [norm_one] at hu
  constructor <;> linarith

theorem horizon_left_canonical_nonzero (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hlarge : 4*potentialMass d.V ≤ ‖s‖) (X : ℝ) :
    canonicalHorizon d s X ≠ 0 := by
  intro he
  have hn := (horizon_left_in_envelope_norm d hVi hs hlarge X).1
  norm_num [horizonLeftINEnvelope,he] at hn

end RWZ
