import RWZ.LowFrequencyActualHorizon
import RWZ.StaticInfinity
import RWZ.ContinuedUPIdentification
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Actual UP low-frequency transfer interface. Anchor matching is OPEN.
No theorem in this module assumes the desired matching limit or cut strength.
The transfer defect is bounded for the actual functions, on a complex germ. -/
namespace RWZ
open Set Filter Metric
open scoped Topology

noncomputable def lowFrequencyActualUPConstant (ell : ℕ) : ℂ :=
  (Nat.doubleFactorial (2*ell-1) : ℂ)

noncomputable def lowFrequencyActualStaticUPState (p : Parity) (ell : ℕ) (X : ℝ) : RadialState :=
  ((staticInfinityMode p ell X : ℂ), ((deriv (staticInfinityMode p ell) X : ℝ) : ℂ))

theorem low_frequency_actual_static_up_transport (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    physicalRadialPropagator (physicalPotential p ell) 0 1 X
      (lowFrequencyActualStaticUPState p ell 1) = lowFrequencyActualStaticUPState p ell X := by
  let f := fun y => (staticInfinityMode p ell y : ℂ)
  have hf (y : ℝ) : HasDerivAt f ((deriv (staticInfinityMode p ell) y : ℝ) : ℂ) y := by
    have h := (static_infinity_actual_mode_derivative p ell hell y).ofReal_comp
    simpa only [(static_infinity_actual_mode_derivative p ell hell y).deriv] using h
  have he : deriv f = fun y => ((deriv (staticInfinityMode p ell) y : ℝ) : ℂ) :=
    funext (fun y => (hf y).deriv)
  have hff (y : ℝ) : HasDerivAt (deriv f)
      (((0:ℂ)^2+(physicalPotential p ell y:ℂ))*f y) y := by
    rw [he]
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,Complex.ofReal_mul] using
      (static_infinity_actual_mode_ode p ell hell y).ofReal_comp
  have ht := physical_radial_propagator_reproduces (physical_potential_properties p ell hell).1
    0 1 (fun y => (hf y).differentiableAt.hasDerivAt) hff X
  simpa only [he,f,lowFrequencyActualStaticUPState] using ht

/-- The finite transfer defect, for the exact prescribed static normalization. -/
noncomputable def lowFrequencyActualUPTransferDefect (p : Parity) (ell : ℕ)
    (s : ℂ) (X : ℝ) : RadialState :=
  lowFrequencyActualUPConstant ell •
    (physicalRadialPropagator (physicalPotential p ell) s 1 X
      (lowFrequencyActualStaticUPState p ell 1) - lowFrequencyActualStaticUPState p ell X)

noncomputable def lowFrequencyActualUPError (p : Parity) (ell : ℕ) (σ : ℝ)
    (s : ℂ) (X : ℝ) : RadialState :=
  s^ell • ContinuedUP.state p ell σ s X -
    lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X

/-- Actual finite-X error reduces EXACTLY to the actual anchor error and a
proved complex-germ transfer defect. This is not an anchor-matching theorem. -/
theorem low_frequency_actual_up_error_transfer (p : Parity) (ell : ℕ)
    (σ : ℝ) (s : ℂ) (X : ℝ) :
    lowFrequencyActualUPError p ell σ s X =
      physicalRadialPropagator (physicalPotential p ell) s 1 X
        (lowFrequencyActualUPError p ell σ s 1) +
      lowFrequencyActualUPTransferDefect p ell s X := by
  simp only [lowFrequencyActualUPError,ContinuedUP.state_initial,
    ContinuedUP.state,lowFrequencyActualUPTransferDefect,map_sub,map_smul,smul_sub,
    physical_radial_propagator_initial,ContinuousLinearMap.id_apply]
  abel

theorem low_frequency_actual_up_transfer_error (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    (fun s : ℂ => lowFrequencyActualUPTransferDefect p ell s X) =O[𝓝 0] (fun s : ℂ => s) := by
  have ha := (physical_radial_propagator_entire (physical_potential_properties p ell hell).1 1 X
    0).clm_apply (differentiableAt_const (lowFrequencyActualStaticUPState p ell 1))
  have h := ((ha.sub_const (lowFrequencyActualStaticUPState p ell X)).const_smul
    (lowFrequencyActualUPConstant ell)).isBigO_sub
  simpa only [lowFrequencyActualUPTransferDefect,low_frequency_actual_static_up_transport p ell hell X,
    sub_self,smul_zero,sub_zero] using h

/-- Both actual UP rows and the fixed static subtraction on the genuine
strict bank sector. The sector does not contain an assigned s=0 value. -/
theorem low_frequency_actual_up_sector_analytic (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => lowFrequencyActualUPError p ell σ s X)
      (ExteriorJost.rayDampingDomain σ) := by
  intro s hs
  exact (((analyticAt_id.pow ell).smul
    (ContinuedUP.state_strict_analytic p ell hell hσ X s hs)).sub analyticAt_const)

theorem low_frequency_actual_up_error_bound (p : Parity) (ell : ℕ)
    (σ : ℝ) (s : ℂ) (X : ℝ) :
    ‖lowFrequencyActualUPError p ell σ s X‖ ≤
      ‖physicalRadialPropagator (physicalPotential p ell) s 1 X‖ *
        ‖lowFrequencyActualUPError p ell σ s 1‖ +
      ‖lowFrequencyActualUPTransferDefect p ell s X‖ := by
  rw [low_frequency_actual_up_error_transfer]
  exact (norm_add_le _ _).trans (add_le_add_right
    (ContinuousLinearMap.le_opNorm _ _) _)

end RWZ
