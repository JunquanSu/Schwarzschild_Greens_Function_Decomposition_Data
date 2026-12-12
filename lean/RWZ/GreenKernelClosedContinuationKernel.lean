import RWZ.GreenKernelClosedContinuationCanonical
import RWZ.GreenKernelHorizonSplit

/-! Fixed finite source/observer parameter limits of the SAME actual full
kernel. Relative pointwise continuity is not an operator limiting-
absorption estimate, analytic continuation across a bank, or an IFT.
-/
namespace RWZ.GreenKernel.ClosedContinuation
open Set Filter MeasureTheory
open scoped Topology

theorem upper_W_closed_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V) :
    ContinuousOn (horizonUpperWronskian V) closedDomain :=
  ((in_closed_continuous hV hVc 0).mul
    ((derivative_closed_continuous (reflectedPotential_integrable hV)
      (hVc.comp continuous_neg) (-0)).neg)).sub
    ((derivative_closed_continuous hV hVc 0).mul (up_closed_continuous hV hVc 0))

theorem upper_W_eq_denominator {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ closedDomain) :
    horizonUpperWronskian V s =
      denominator (Volt.inClassical hs.1 hs.2 hV hVc) (Volt.upClassical hs.1 hs.2 hV hVc) := by
  change complexHorizonIN V s 0*(-deriv (complexHorizonIN (reflectedPotential V) s) (-0))-
      deriv (complexHorizonIN V s) 0*complexHorizonIN (reflectedPotential V) s (-0) =
    complexHorizonIN V s 0*deriv (Volt.upClassical hs.1 hs.2 hV hVc).value 0-
      complexHorizonIN (reflectedPotential V) s (-0)*deriv (complexHorizonIN V s) 0
  rw [RealBoundary.up_derivative]
  ring

theorem quotient_eq_radial {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s ∈ closedDomain) (X Y : ℝ) :
    horizonUpperQuotient V s X Y =
      radialKernel (Volt.inClassical hs.1 hs.2 hV hVc) (Volt.upClassical hs.1 hs.2 hV hVc) X Y := by
  unfold horizonUpperQuotient
  rw [upper_W_eq_denominator hV hVc hs]
  rfl

theorem upper_W_boundary_nonzero {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) : horizonUpperWronskian V s ≠ 0 := by
  rw [upper_W_eq_denominator hV hVc ⟨hs.ge,hs0⟩]
  exact RealBoundary.constructed_W_nonzero hs hs0 hV hVc

/-- Arbitrary signed real L1 V is allowed at the nonzero boundary.
W!=0 is derived from the actual conserved-current theorem. -/
theorem quotient_boundary_continuous {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) (X Y : ℝ) :
    ContinuousWithinAt (fun v => horizonUpperQuotient V v X Y) closedDomain s :=
  ((in_closed_continuous hV hVc (min X Y) s ⟨hs.ge,hs0⟩).mul
    (up_closed_continuous hV hVc (max X Y) s ⟨hs.ge,hs0⟩)).div
    (upper_W_closed_continuous hV hVc s ⟨hs.ge,hs0⟩)
    (upper_W_boundary_nonzero hV hVc hs hs0)

theorem physical_quotient_closed_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    ContinuousOn (fun s => horizonUpperQuotient (physicalPotential p ell) s X Y) closedDomain := by
  have hi := (physical_potential_properties p ell hell).2.1
  have hc := (physical_potential_properties p ell hell).1
  intro s hs
  apply ((in_closed_continuous hi hc (min X Y) s hs).mul
    (up_closed_continuous hi hc (max X Y) s hs)).div (upper_W_closed_continuous hi hc s hs)
  rw [upper_W_eq_denominator hi hc hs]
  exact RealBoundary.physical_closed_W_nonzero p ell hell hs.1 hs.2

theorem open_subset_closed : complexHorizonHalfPlane ⊆ closedDomain := by
  intro s hs
  exact ⟨hs.le,by intro he; simp [he,complexHorizonHalfPlane] at hs⟩

/-- Actual full quotient tends to the ACTUAL classical boundary kernel.
The two source positions are fixed; no whole-operator topology occurs. -/
theorem quotient_boundary_limit {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) (X Y : ℝ) :
    Tendsto (fun v => horizonUpperQuotient V v X Y) (𝓝[complexHorizonHalfPlane] s)
      (𝓝 (radialKernel (Volt.inClassical hs.ge hs0 hV hVc)
        (Volt.upClassical hs.ge hs0 hV hVc) X Y)) := by
  rw [←quotient_eq_radial hV hVc ⟨hs.ge,hs0⟩ X Y]
  exact ((quotient_boundary_continuous hV hVc hs hs0 X Y).mono open_subset_closed).tendsto

/-- Direct consumer of MAIN's actual physical interior kernel, along ANY
genuine interior parameter approach. No boundary kernel limit is input. -/
theorem physical_kernel_tendsto (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) (X Y : ℝ)
    {α : Type*} {l : Filter α} {q : α → ℂ}
    (hq : Tendsto q l (𝓝 s)) (hqpos : ∀ a, 0 < (q a).re) :
    Tendsto (fun a => upperPhysicalKernel p ell hell (q a) (hqpos a) X Y) l
      (𝓝 (radialKernel
        (Volt.inClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) X Y)) := by
  have hi := (physical_potential_properties p ell hell).2.1
  have hc := (physical_potential_properties p ell hell).1
  have hqin : Tendsto q l (𝓝[complexHorizonHalfPlane] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq,Eventually.of_forall hqpos⟩
  have ht := (quotient_boundary_limit hi hc hs hs0 X Y).comp hqin
  exact ht.congr' (Eventually.of_forall (fun a =>
    HorizonSplit.physical_full_value p ell hell (hqpos a) X Y))

theorem physical_kernel_rightApproach (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s.re = 0) (hs0 : s ≠ 0) (X Y : ℝ) :
    Tendsto (fun n => upperPhysicalKernel p ell hell (rightApproach s n)
        (rightApproach_positive hs.ge n) X Y) atTop
      (𝓝 (radialKernel
        (Volt.inClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1)
        (Volt.upClassical hs.ge hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1) X Y)) :=
  physical_kernel_tendsto p ell hell hs hs0 X Y (rightApproach_tendsto s)
    (rightApproach_positive hs.ge)

end RWZ.GreenKernel.ClosedContinuation

#print axioms RWZ.GreenKernel.ClosedContinuation.quotient_boundary_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.physical_quotient_closed_continuous
#print axioms RWZ.GreenKernel.ClosedContinuation.physical_kernel_tendsto
#print axioms RWZ.GreenKernel.ClosedContinuation.physical_kernel_rightApproach
