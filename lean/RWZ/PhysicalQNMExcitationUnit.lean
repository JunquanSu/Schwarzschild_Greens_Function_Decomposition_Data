import RWZ.PhysicalIncidenceN1

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- The SAME unit UP construction at parameter -s, rather than a raw
continued bank on the wrong damping side of a frequency disk. -/
noncomputable def opposite (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  complexHorizonIN (reflectedPotential (physicalPotential .axial ell)) (-s) (-X)

noncomputable def oppositeState (ell : ℕ) (s : ℂ) (X : ℝ) : RadialState :=
  (opposite ell s X,deriv (opposite ell s) X)

noncomputable def oppositeNormalized (ell : ℕ) (s : ℂ) (X : ℝ) : RadialState :=
  (opposite ell s X,deriv (opposite ell s) X/s)

theorem unit_errors {V : ℝ → ℝ} {z : ℂ} (hz : 0 < z.re)
    (hVi : Integrable V) (hVc : Continuous V) (hlarge : 4*potentialMass V ≤ ‖z‖) (X : ℝ) :
    ‖complexHorizonIN V z X/Complex.exp (z*(X:ℂ))-1‖ ≤ 4*potentialMass V/‖z‖ ∧
    ‖deriv (complexHorizonIN V z) X/(z*Complex.exp (z*(X:ℂ)))-1‖ ≤ 4*potentialMass V/‖z‖ := by
  have hz0 := (positive_parameter_nonresonant z hz).1
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hQ : 0 ≤ potentialMass V := integral_nonneg fun x => abs_nonneg _
  have hsmall : potentialMass V < ‖z‖ := by linarith
  have hq : potentialMass V/‖z‖ ≤ 1/4 := (div_le_iff₀ hn).mpr (by linarith)
  have hh : (1/2:ℝ) ≤ 1-potentialMass V/‖z‖ := by linarith
  have hi : (1-potentialMass V/‖z‖)⁻¹ ≤ 2 := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hh
  have hbound := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hi hn.le) hQ
  have he := complex_horizon_envelope_error hz.le hz0 hVi hsmall X
  have hd := complex_horizon_in_derivative_error hz.le hz0 hVi hsmall hVc X
  constructor
  · have hv : complexHorizonIN V z X/Complex.exp (z*(X:ℂ)) = complexHorizonEnvelope V z X := by
      unfold complexHorizonIN
      field_simp
    rw [hv]
    apply (he.trans hbound).trans
    convert mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤4) (div_nonneg hQ hn.le) using 1 <;> ring
  · apply hd.trans
    convert mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ)≤2) using 1 <;> ring

theorem opposite_derivative (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ} (hs : s.re < 0) (X : ℝ) :
    deriv (opposite ell s) X =
      -deriv (complexHorizonIN (reflectedPotential (physicalPotential .axial ell)) (-s)) (-X) :=
  Volt.Hol.up_derivative_value (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1 (by simpa using neg_pos.mpr hs) X

theorem opposite_unit_errors (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ} (hs : s.re < 0)
    (hlarge : 4*potentialMass (physicalPotential .axial ell) ≤ ‖s‖) (X : ℝ) :
    ‖opposite ell s X/Complex.exp (s*(X:ℂ))-1‖ ≤ 4*potentialMass (physicalPotential .axial ell)/‖s‖ ∧
    ‖deriv (opposite ell s) X/(s*Complex.exp (s*(X:ℂ)))-1‖ ≤ 4*potentialMass (physicalPotential .axial ell)/‖s‖ := by
  have he := unit_errors (z:= -s) (V:=reflectedPotential (physicalPotential .axial ell))
    (by simpa using neg_pos.mpr hs) (reflectedPotential_integrable
      (physical_potential_properties .axial ell hell).2.1)
    ((physical_potential_properties .axial ell hell).1.comp continuous_neg)
    (by simpa only [reflectedPotential_mass,norm_neg] using hlarge) (-X)
  have hx : (-s)*((-X:ℝ):ℂ) = s*(X:ℂ) := by push_cast; ring
  rw [hx,reflectedPotential_mass,norm_neg] at he
  constructor
  · exact he.1
  · rw [opposite_derivative ell hell hs]
    simpa only [neg_mul,neg_div,div_neg] using he.2

theorem opposite_state_analytic (ell : ℕ) (hell : 2 ≤ ell) (X : ℝ)
    {s : ℂ} (hs : s.re < 0) : AnalyticAt ℂ (fun t => oppositeState ell t X) s := by
  exact (Volt.Hol.up_full_state_analytic (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1 X (-s)
    (by change 0 < (-s).re; simpa using neg_pos.mpr hs)).comp (f:=fun t : ℂ => -t) analyticAt_id.neg

theorem opposite_actual_bank (ell : ℕ) (hell : 2 ≤ ell) {s : ℂ} (hs : s.re < 0)
    (hd : 0 ≤ (ExteriorJost.damping s 1).re) (X : ℝ) :
    oppositeState ell s X = ContinuedUP.state .axial ell (-1) (-s) X := by
  have hm : 0 < (-s).re := by simpa using neg_pos.mpr hs
  have hm0 := (positive_parameter_nonresonant (-s) hm).1
  have hdm : 0 ≤ (ExteriorJost.damping (-s) (-1)).re := by
    simpa only [RightJost.opposite_damping] using hd
  exact (ContinuedUP.state_eq_UP_closed .axial ell hell (Or.inr rfl) hm.le hm0 hdm X).symm

end RWZ.PhysicalQNMExcitation
