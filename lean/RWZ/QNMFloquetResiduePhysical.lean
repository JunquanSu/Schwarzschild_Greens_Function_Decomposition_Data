import RWZ.QNMFloquetResiduePhysicalSelected

/-! Exact actual physical QNM monodromy dictionary. No WKB matching or
first-correction coefficient is supplied or inferred. -/
namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost
open scoped Topology

/-- Printed exact normalization of the signed radial source+1 residue. -/
theorem residue_explicit (p : Parity) (ell : ℕ) (σ h : ℝ) (s : ℂ) (X Y : ℝ) :
    residue p ell σ h s X Y =
      -(Complex.exp (2*(Real.pi:ℂ)*Complex.I*s)-(Complex.exp (2*(Real.pi:ℂ)*Complex.I*s))⁻¹)*
        ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y/
          (2*s*deriv (kappa p ell σ h) s) := by
  rw [residue,gap_explicit]

end RWZ.QNMFloquetResiduePhysical
