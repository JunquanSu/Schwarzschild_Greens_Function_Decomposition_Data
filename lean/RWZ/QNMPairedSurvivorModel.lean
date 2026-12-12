import RWZ.QNMPairedSurvivorRoot

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

noncomputable def rootDelta (ell : ℕ) (hell : 2≤ell) (n : ℕ) : ℂ :=
  sPole ell hell n-PhysicalQNM.center n

noncomputable def factorRatio (z : ℂ) : ℂ := (3+Complex.exp (-4*(Real.pi:ℂ)*Complex.I*z))/4

/-- Exact finite model ratios, before the actual radial consumer is used.
These are algebraic functions of the actual root; no physical solution is
redefined by this model. -/
noncomputable def radialRatio (ell : ℕ) (m n : ℕ) (z : ℂ) : ℂ :=
  match m with
  | 0 => (1-(QNMFirstCorrection.alpha ell:ℂ)*eps n)*Complex.exp (-2*(Real.pi:ℂ)*Complex.I*z)
  | 1 => factorRatio z
  | _+2 => Complex.exp (2*(Real.pi:ℂ)*Complex.I*z)*factorRatio z*factorRatio z*
      (1-(QNMFirstCorrection.alpha ell:ℂ)*eps n)⁻¹

noncomputable def relativeModel (ell : ℕ) (hell : 2≤ell) (m n : ℕ) (delta : ℝ) : ℂ :=
  (-(realCenter n:ℂ)/sPole ell hell n)*radialRatio ell m n (rootDelta ell hell n)*
    Complex.exp ((delta:ℂ)*rootDelta ell hell n)

theorem alpha_beta (ell : ℕ) :
    (QNMFirstCorrection.alpha ell:ℂ) = -3*(Real.pi:ℂ)*(beta ell:ℂ) := by
  unfold beta
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem radialRatio_first (ell : ℕ) (hell : 2≤ell) {m : ℕ} (hm : m≤2) :
    FirstExpansion (fun n=>radialRatio ell m n (rootDelta ell hell n))
      ((beta ell:ℂ)*coefficient m 0) := by
  have hfactor : FirstExpansion (fun n=>factorRatio (rootDelta ell hell n))
      (((-4*(Real.pi:ℂ)*Complex.I)*shift ell)/4) :=
    (actual_root_exponential_first ell hell (-4*(Real.pi:ℂ)*Complex.I)).quarter
  have hc : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases hc with rfl|rfl|rfl
  · have h := (firstExpansion_eta ell).mul
      (actual_root_exponential_first ell hell (-2*(Real.pi:ℂ)*Complex.I))
    change FirstExpansion _ _ at h
    convert h using 1
    rw [alpha_beta]
    unfold coefficient shift
    push_cast
    ring_nf
    all_goals simp [Complex.I_sq]
    all_goals ring
  · convert hfactor using 1
    unfold coefficient shift
    push_cast
    ring_nf
    all_goals simp [Complex.I_sq]
    all_goals ring
  · have h := (((actual_root_exponential_first ell hell (2*(Real.pi:ℂ)*Complex.I)).mul hfactor).mul hfactor).mul
      (firstExpansion_eta_inverse ell hell)
    convert h using 1
    rw [alpha_beta]
    unfold coefficient shift
    push_cast
    ring_nf

theorem relativeModel_first (ell : ℕ) (hell : 2≤ell) {m : ℕ} (hm : m≤2) (delta : ℝ) :
    FirstExpansion (fun n=>relativeModel ell hell m n delta)
      ((beta ell:ℂ)*coefficient m delta) := by
  have h := ((actual_inverse_frequency_first ell hell).mul (radialRatio_first ell hell hm)).mul
    (actual_root_exponential_first ell hell (delta:ℂ))
  convert h using 1
  unfold coefficient shift
  push_cast
  ring

end RWZ.QNMPairedSurvivor
