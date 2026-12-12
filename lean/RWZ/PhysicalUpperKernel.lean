import RWZ.GreenKernelVolterraPhysical
import RWZ.DarbouxKernel

/-! Ordinary physical upper-half-plane consumers without a mass cutoff.
They reuse the unchanged actual IN/UP values; only the proof domain grows.
This module does not extend the restricted bounded-Born inverse identity. -/
namespace RWZ
open Filter Set MeasureTheory GreenKernel
open scoped Topology

theorem upper_kernel_in_unit {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hVi : Integrable V) (hVc : Continuous V) :
    let I := GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1 hVi hVc
    Tendsto (fun X => I.value X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
      Tendsto (fun X => deriv I.value X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1) := by
  exact ⟨GreenKernel.Volt.in_unit_boundary hs.le (positive_parameter_nonresonant s hs).1 hVi hVc,
    GreenKernel.Volt.in_derivative_unit_boundary hs.le (positive_parameter_nonresonant s hs).1 hVi hVc⟩

theorem upper_kernel_up_unit {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hVi : Integrable V) (hVc : Continuous V) :
    let U := GreenKernel.Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1 hVi hVc
    Tendsto (fun X => U.value X/Complex.exp (-s*(X:ℂ))) atTop (𝓝 1) ∧
      Tendsto (fun X => deriv U.value X/(-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 1) := by
  let R := GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
    (reflectedPotential_integrable hVi) (hVc.comp continuous_neg)
  have hR := upper_kernel_in_unit hs (reflectedPotential_integrable hVi) (hVc.comp continuous_neg)
  have hv := hR.1.comp tendsto_neg_atTop_atBot
  have hd := hR.2.comp tendsto_neg_atTop_atBot
  dsimp only
  constructor
  · convert hv using 1
    ext X
    simp only [GreenKernel.Volt.upClassical,GreenKernel.Volt.inClassical,
      GreenKernel.classicalOfState,Complex.ofReal_neg,mul_neg,neg_mul,Function.comp_apply]
  · have hdr (X : ℝ) :
        deriv (GreenKernel.Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1 hVi hVc).value X =
          -deriv R.value (-X) := by
      change deriv (R.value ∘ Neg.neg) X = -deriv R.value (-X)
      simpa only [neg_smul,one_smul] using
        ((R.hasDeriv_value (-X)).scomp X (hasDerivAt_id X).neg).deriv
    convert hd using 1
    ext X
    rw [hdr]
    change -deriv R.value (-X)/(-s*Complex.exp (-s*(X:ℂ))) =
      deriv R.value (-X)/(s*Complex.exp (s*((-X:ℝ):ℂ)))
    simp [Complex.ofReal_neg,mul_neg,neg_mul]

theorem upper_kernel_canonical_eq (d : PhysicalHorizonExpansion) (hVi : Integrable d.V)
    (s : ℂ) (hs : 0 < s.re) : canonicalHorizon d s = complexHorizonIN d.V s := by
  let H := GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1 hVi d.continuous
  have hu := upper_kernel_in_unit hs hVi d.continuous
  exact (canonical_horizon_unique d s hs H.hasDeriv_value H.hasDeriv_first hu.1 hu.2).symm

noncomputable def upperPhysicalKernel (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (X Y : ℝ) : ℂ :=
  GreenKernel.radialKernel
    (GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1)
    (GreenKernel.Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1) X Y

/-- The actual kernel has the required source jump throughout the physical
upper half-plane, including frequencies excluded by the old mass cutoff. -/
theorem upper_physical_kernel_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (Y : ℝ) :
    derivWithin (fun X => upperPhysicalKernel p ell hell s hs X Y) (Ici Y) Y-
      derivWithin (fun X => upperPhysicalKernel p ell hell s hs X Y) (Iic Y) Y = 1 := by
  exact GreenKernel.radialKernel_derivative_jump _ _
    (GreenKernel.Volt.physical_all_UHP_W_nonzero p ell hell hs) Y

theorem upper_physical_kernel_reciprocity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (X Y : ℝ) :
    upperPhysicalKernel p ell hell s hs X Y = upperPhysicalKernel p ell hell s hs Y X :=
  GreenKernel.radialKernel_reciprocity _ _ X Y

theorem upper_physical_kernel_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) :
    Continuous (fun XY : ℝ × ℝ => upperPhysicalKernel p ell hell s hs XY.1 XY.2) :=
  GreenKernel.radialKernel_continuous _ _

theorem upper_physical_kernel_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (X Y : ℝ) (hXY : X ≠ Y) :
    deriv (deriv (fun Z => upperPhysicalKernel p ell hell s hs Z Y)) X =
      (s^2+(physicalPotential p ell X:ℂ))*upperPhysicalKernel p ell hell s hs X Y :=
  GreenKernel.radialKernel_ode _ _ hXY

/-- Both actual ordinary kernels are constructed from their unit endpoint
solutions, and W nonzero is derived from the actual positive RW potential.
No potential-mass, endpoint, W-factor or parity conclusion is a premise. -/
theorem upper_kernel_physical_parity {L : ℝ} (hL : 6 ≤ L)
    (s : ℂ) (hs : 0 < s.re) (hp : (darbouxGamma L:ℂ)-s ≠ 0) (X Y : ℝ) :
    let IR := GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_rw_integrable hL) (physical_rw_continuous L)
    let UR := GreenKernel.Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_rw_integrable hL) (physical_rw_continuous L)
    let IZ := GreenKernel.Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_zerilli_integrable (by linarith : 2 ≤ (L-2)/2))
      (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2))
    let UZ := GreenKernel.Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
      (physical_zerilli_integrable (by linarith : 2 ≤ (L-2)/2))
      (physical_zerilli_continuous (by linarith : 2 ≤ (L-2)/2))
    GreenKernel.denominator IZ UZ = GreenKernel.denominator IR UR ∧
      GreenKernel.radialKernel IZ UZ X Y =
        darbouxWave (physicalDarbouxU L) IR.value (min X Y)*
          darbouxWave (physicalDarbouxU L) UR.value (max X Y)/
          (((darbouxGamma L:ℂ)^2-s^2)*GreenKernel.denominator IR UR) := by
  dsimp only
  apply physical_jost_pair_kernel_parity hL s hs hp
  · exact GreenKernel.Volt.positive_constructed_W_nonzero hs _ _
      (fun X => (physical_rw_positive hL X).le)
  · exact upper_kernel_in_unit hs _ _
  · exact upper_kernel_up_unit hs _ _
  · exact upper_kernel_in_unit hs _ _
  · exact upper_kernel_up_unit hs _ _

end RWZ
