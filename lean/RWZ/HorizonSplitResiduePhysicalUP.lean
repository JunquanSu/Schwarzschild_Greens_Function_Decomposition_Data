import RWZ.HorizonSplitResidueConnection
import RWZ.GreenKernelPhysical

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Pointwise actual unit-UP connection on its proved Volterra domain.
This does not construct its continuation to the horizon pole lattice. -/
theorem horizon_physical_up_connection (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : 0 < s.re) (hsmall : potentialMass d.V < ‖s‖)
    (hms : HorizonNonresonant (-s)) :
    (GreenKernel.upSolution hs hVi d.continuous hsmall).value = fun X =>
      horizonUpConnectionA d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value*
        canonicalHorizon d (-s) X+
      horizonUpConnectionB d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value*
        canonicalHorizon d s X :=
  horizon_up_connection d s (positive_parameter_nonresonant s hs).1
    (positive_parameter_nonresonant s hs).2 hms _
    (GreenKernel.upSolution hs hVi d.continuous hsmall).hasDeriv_value
    (GreenKernel.upSolution hs hVi d.continuous hsmall).hasDeriv_first

/-- Nonzero actual physical connection denominator is inherited from the
proved IN/UP nonzero Wronskian, not supplied as a connection premise. -/
theorem horizon_physical_up_connectionA_ne_zero (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (s : ℂ) (hs : 0 < s.re) (hsmall : potentialMass d.V < ‖s‖) :
    horizonUpConnectionA d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value ≠ 0 := by
  have he : (GreenKernel.inSolution hs hVi d.continuous hsmall).value = canonicalHorizon d s :=
    (canonical_horizon_volterra d hVi s hs hsmall).symm
  have hw := GreenKernel.in_up_denominator_ne_zero hs hVi d.continuous hsmall
  unfold GreenKernel.denominator GreenKernel.wronskianAt wronskian at hw
  rw [he] at hw
  unfold horizonUpConnectionA
  apply div_ne_zero
  · convert hw using 1 <;> ring
  · exact mul_ne_zero (by norm_num) (positive_parameter_nonresonant s hs).1

/-- The actual UP quotient admits the paper's direct/reflected split on the
existing UP domain. No analyticity/no-pole conclusion at a resonance follows. -/
theorem horizon_physical_up_split (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : 0 < s.re) (hsmall : potentialMass d.V < ‖s‖)
    (hms : HorizonNonresonant (-s)) (X Y : ℝ) :
    horizonUpQuotient d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value X Y =
      horizonDirectSplit d s X Y+
        horizonConnectedReflectedSplit d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value X Y :=
  horizon_up_split_identity d s (positive_parameter_nonresonant s hs).1
    (positive_parameter_nonresonant s hs).2 hms _
    (GreenKernel.upSolution hs hVi d.continuous hsmall).hasDeriv_value
    (GreenKernel.upSolution hs hVi d.continuous hsmall).hasDeriv_first
    (horizon_physical_up_connectionA_ne_zero d hVi s hs hsmall) X Y

theorem horizon_physical_up_quotient_is_radialKernel (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (s : ℂ) (hs : 0 < s.re)
    (hsmall : potentialMass d.V < ‖s‖) (X Y : ℝ) :
    horizonUpQuotient d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value X Y =
      GreenKernel.radialKernel (GreenKernel.inSolution hs hVi d.continuous hsmall)
        (GreenKernel.upSolution hs hVi d.continuous hsmall) X Y := by
  have he : (GreenKernel.inSolution hs hVi d.continuous hsmall).value = canonicalHorizon d s :=
    (canonical_horizon_volterra d hVi s hs hsmall).symm
  unfold horizonUpQuotient GreenKernel.radialKernel GreenKernel.kernel
    GreenKernel.denominator GreenKernel.wronskianAt wronskian
  rw [he]
  congr 1
  ring

/-- On the proved UP domain the conditional reflected difference agrees
with the physical connection construction, pointwise. Continuation of this
identity to a resonance remains a separate, explicit OPEN obligation. -/
theorem horizon_physical_up_reflected_is_difference (d : PhysicalHorizonExpansion)
    (hVi : Integrable d.V) (s : ℂ) (hs : 0 < s.re)
    (hsmall : potentialMass d.V < ‖s‖) (hms : HorizonNonresonant (-s)) (X Y : ℝ) :
    horizonConnectedReflectedSplit d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value X Y =
      horizonUpQuotient d s (GreenKernel.upSolution hs hVi d.continuous hsmall).value X Y-
        horizonDirectSplit d s X Y := by
  linear_combination -(horizon_physical_up_split d hVi s hs hsmall hms X Y)

end RWZ
