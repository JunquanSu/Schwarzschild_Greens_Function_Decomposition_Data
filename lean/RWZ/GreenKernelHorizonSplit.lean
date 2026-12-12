import RWZ.GreenKernelVolterraHolomorphicGreen
import RWZ.HorizonSplitResidueUpper

/-! Mass-free consumption of the ACTUAL horizon B/A reflected split.
No split is redefined. The existing Cramer's-rule connection and split
algebra are reused after proving the actual nonzero coefficient A.
-/
namespace RWZ.GreenKernel.HorizonSplit
open Set Filter MeasureTheory
open scoped Topology

theorem up_state (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) :
    (∀ X, HasDerivAt (horizonUpperUP d.V s) (deriv (horizonUpperUP d.V s) X) X) ∧
    (∀ X, HasDerivAt (deriv (horizonUpperUP d.V s))
      ((s^2+(d.V X:ℂ))*horizonUpperUP d.V s X) X) := by
  let U := Volt.upClassical hs.le (by intro he; simp [he] at hs) hVi d.continuous
  exact ⟨U.hasDeriv_value,U.hasDeriv_first⟩

theorem up_derivative (V : ℝ → ℝ) (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) (X : ℝ) :
    deriv (horizonUpperUP V s) X = horizonUpperUPprime V s X :=
  Volt.Hol.up_derivative_value hVi hVc hs X

theorem wronskian_eq_raw {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) :
    horizonUpperWronskian V s =
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun X => complexHorizonIN (reflectedPotential V) s (-X)) 0) := by
  rw [Volt.Hol.up_derivative_value hVi hVc hs 0]
  dsimp [horizonUpperWronskian,horizonUpperUPprime,horizonUpperUP,RWZ.wronskian]
  ring

theorem wronskian_nonzero {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    (hpos : ∀ X, 0 ≤ V X) {s : ℂ} (hs : 0 < s.re) :
    horizonUpperWronskian V s ≠ 0 := by
  rw [wronskian_eq_raw hVi hVc hs]
  exact Volt.Hol.wronskian_nonzero hVi hVc hpos hs

theorem quotient_eq_raw {V : ℝ → ℝ} (hVi : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : 0 < s.re) (X Y : ℝ) :
    horizonUpperQuotient V s X Y =
      complexHorizonIN V s (min X Y)*
        complexHorizonIN (reflectedPotential V) s (-(max X Y)) /
      RWZ.wronskian (complexHorizonIN V s 0) (deriv (complexHorizonIN V s) 0)
        (complexHorizonIN (reflectedPotential V) s (-0))
        (deriv (fun Z => complexHorizonIN (reflectedPotential V) s (-Z)) 0) := by
  unfold horizonUpperQuotient
  rw [wronskian_eq_raw hVi hVc hs]
  rfl

theorem physical_full_value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 < s.re) (X Y : ℝ) :
    horizonUpperQuotient (physicalPotential p ell) s X Y = upperPhysicalKernel p ell hell s hs X Y := by
  rw [quotient_eq_raw (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1 hs X Y]
  exact (Volt.Hol.upperPhysicalKernel_value p ell hell s hs X Y).symm

/-- Actual full kernel regularity is derived from the fixed actual IN/UP
family and positive-energy nonzero W, not supplied as a no-pole premise. -/
theorem full_analytic (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) {s : ℂ} (hs : 0 < s.re) (X Y : ℝ) :
    AnalyticAt ℂ (fun t => horizonUpperQuotient d.V t X Y) s := by
  have hh := Volt.Hol.quotient_analytic hVi d.continuous hpos X Y s hs
  have he : (fun t => horizonUpperQuotient d.V t X Y) =ᶠ[𝓝 s]
      (fun t => complexHorizonIN d.V t (min X Y)*
        complexHorizonIN (reflectedPotential d.V) t (-(max X Y)) /
      RWZ.wronskian (complexHorizonIN d.V t 0) (deriv (complexHorizonIN d.V t) 0)
        (complexHorizonIN (reflectedPotential d.V) t (-0))
        (deriv (fun Z => complexHorizonIN (reflectedPotential d.V) t (-Z)) 0)) := by
    filter_upwards [complex_horizon_halfplane_open.mem_nhds hs] with t ht
    exact quotient_eq_raw hVi d.continuous ht X Y
  exact hh.congr he.symm

theorem connectionA_nonzero (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) {s : ℂ} (hs : 0 < s.re) :
    horizonUpConnectionA d s (horizonUpperUP d.V s) ≠ 0 := by
  have he := upper_kernel_canonical_eq d hVi s hs
  have hw := wronskian_nonzero hVi d.continuous hpos hs
  unfold horizonUpConnectionA
  simp only [he]
  apply div_ne_zero
  · rw [up_derivative d.V hVi d.continuous hs 0]
    exact hw
  · exact mul_ne_zero (by norm_num) (positive_parameter_nonresonant s hs).1

theorem up_quotient_eq_full (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (X Y : ℝ) :
    horizonUpQuotient d s (horizonUpperUP d.V s) X Y = horizonUpperQuotient d.V s X Y := by
  unfold horizonUpQuotient horizonUpperQuotient
  rw [upper_kernel_canonical_eq d hVi s hs,up_derivative d.V hVi d.continuous hs 0]
  rfl

theorem up_connection (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    {s : ℂ} (hs : 0 < s.re) (hms : HorizonNonresonant (-s)) :
    horizonUpperUP d.V s = fun X =>
      horizonUpConnectionA d s (horizonUpperUP d.V s)*canonicalHorizon d (-s) X+
      horizonUpConnectionB d s (horizonUpperUP d.V s)*canonicalHorizon d s X :=
  horizon_up_connection d s (positive_parameter_nonresonant s hs).1
    (positive_parameter_nonresonant s hs).2 hms _ (up_state d hVi hs).1 (up_state d hVi hs).2

/-- The actual coefficient-defined B/A split identity. No reflected object
is assigned by subtraction; the subtraction identity is a consequence. -/
theorem full_eq_direct_add_reflected (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) {s : ℂ} (hs : 0 < s.re)
    (hms : HorizonNonresonant (-s)) (X Y : ℝ) :
    horizonUpperQuotient d.V s X Y =
      horizonDirectSplit d s X Y+horizonUpperReflectedSplit d s X Y := by
  rw [←up_quotient_eq_full d hVi hs X Y]
  exact horizon_up_split_identity d s (positive_parameter_nonresonant s hs).1
    (positive_parameter_nonresonant s hs).2 hms _ (up_state d hVi hs).1
    (up_state d hVi hs).2 (connectionA_nonzero d hVi hpos hs) X Y

theorem reflected_eq_full_sub_direct (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (hpos : ∀ X, 0 ≤ d.V X) {s : ℂ} (hs : 0 < s.re)
    (hms : HorizonNonresonant (-s)) (X Y : ℝ) :
    horizonUpperReflectedSplit d s X Y = horizonUpperQuotient d.V s X Y-horizonDirectSplit d s X Y := by
  linear_combination -(full_eq_direct_add_reflected d hVi hpos hs hms X Y)

end RWZ.GreenKernel.HorizonSplit

#print axioms RWZ.GreenKernel.HorizonSplit.full_analytic
#print axioms RWZ.GreenKernel.HorizonSplit.connectionA_nonzero
#print axioms RWZ.GreenKernel.HorizonSplit.full_eq_direct_add_reflected
