import RWZ.QNMFloquetResidueAlgebra
import RWZ.HorizonFloquet
import RWZ.PhysicalIncidenceDerivative
import RWZ.PhysicalIncidenceProjectorMonodromy

/-! Actual physical columns at the fixed real anchor -h. The companion's
second row divides by s, including when its wave parameter is -s. -/
namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost
open scoped Topology

noncomputable def upState (p : Parity) (ell : ℕ) (σ h : ℝ) (s : ℂ) : RadialState :=
  (ContinuedUP.value p ell σ s (-h),ContinuedUP.first p ell σ s (-h)/s)

noncomputable def inState (p : Parity) (ell : ℕ) (hell : 2≤ell) (h : ℝ) (s : ℂ) : RadialState :=
  horizonFloquetCanonicalState p ell hell s s (-h)

noncomputable def outState (p : Parity) (ell : ℕ) (hell : 2≤ell) (h : ℝ) (s : ℂ) : RadialState :=
  horizonFloquetCanonicalState p ell hell s (-s) (-h)

noncomputable def gap (s : ℂ) : ℂ := horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)

noncomputable def coefficient (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ h : ℝ) (s : ℂ) : ℂ :=
  horizonStateDet (outState p ell hell h s) (upState p ell σ h s)/2

noncomputable def kappa (p : Parity) (ell : ℕ) (σ h : ℝ) (s : ℂ) : ℂ :=
  QNMFloquetResidue.kappa (horizonMonodromyOperator p ell h s) (upState p ell σ h s)

theorem incoming_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    (ContinuedUP.incoming p ell hell s).value = canonicalHorizon (horizonArcExpansion p ell hell) s := by
  cases p <;> rfl

theorem in_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) (h : ℝ) (s : ℂ) :
    inState p ell hell h s =
      ((ContinuedUP.incoming p ell hell s).value (-h),
       deriv (ContinuedUP.incoming p ell hell s).value (-h)/s) := by
  rw [incoming_dictionary]
  rfl

theorem opposite_multiplier (s : ℂ) : horizonFloquetMultiplier (-s)=(horizonFloquetMultiplier s)⁻¹ := by
  simp only [horizonFloquetMultiplier,mul_neg,Complex.exp_neg]

theorem gap_explicit (s : ℂ) :
    gap s=Complex.exp (2*(Real.pi:ℂ)*Complex.I*s)-(Complex.exp (2*(Real.pi:ℂ)*Complex.I*s))⁻¹ := by
  rw [gap,opposite_multiplier]
  rfl

theorem gap_nonzero {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) : gap s≠0 := by
  intro hz
  have he := congrArg norm (sub_eq_zero.mp hz)
  simp only [horizonFloquetMultiplier,Complex.norm_exp] at he
  have he' : -2*Real.pi*s.im=2*Real.pi*s.im :=
    Real.exp_injective (by simpa [Complex.mul_re,Complex.mul_im] using he)
  have hi : s.im=0 := by nlinarith [Real.pi_pos]
  change 0<(damping s σ).re at hs
  simp [damping,speed,Complex.mul_re,hi] at hs

theorem opposite_bank {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) :
    -s∈rayDampingDomain (-σ) := by
  change 0<(damping (-s) (-σ)).re
  rwa [RightJost.opposite_damping]

theorem physical_columns (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h) :
    horizonStateDet (inState p ell hell h s) (outState p ell hell h s) = -2 ∧
    horizonMonodromyOperator p ell h s (inState p ell hell h s) =
      horizonFloquetMultiplier s • inState p ell hell h s ∧
    horizonMonodromyOperator p ell h s (outState p ell hell h s) =
      horizonFloquetMultiplier (-s) • outState p ell hell h s := by
  have hs0 := ((ContinuedUP.strict_subset_closed σ) hs).2
  have hn := full_kernel_bank_nonresonant hs
  have hmn := full_kernel_bank_nonresonant (opposite_bank hs)
  exact ⟨horizon_floquet_canonical_determinant p ell hell s hs0 hn hmn (-h),
    horizon_floquet_eigenstate_plus p ell hell s hs0 hn h hh,
    horizon_floquet_eigenstate_minus p ell hell s hs0 hmn h hh⟩

/-- The determinant incidence uses the SAME physical W and shared-s row. -/
theorem incidence_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ h : ℝ) {s : ℂ} (hs : s≠0) :
    -horizonStateDet (inState p ell hell h s) (upState p ell σ h s)/2 =
      PhysicalIncidence.Ainc p ell hell σ s := by
  rw [in_dictionary,PhysicalIncidence.Ainc_at p ell hell σ s (-h)]
  simp only [upState,horizonStateDet,RWZ.wronskian,Prod.fst,Prod.snd]
  field_simp [hs]
  ring

/-- Exact actual factorization, with neither a supplied matching identity
nor division by the spectral gap. -/
theorem physical_factorization (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h) :
    kappa p ell σ h s=gap s*coefficient p ell hell σ h s*PhysicalIncidence.Ainc p ell hell σ s := by
  have hc := physical_columns p ell hell hs h hh
  have he := QNMFloquetResidue.kappa_factorization (horizonMonodromyOperator p ell h s)
    (inState p ell hell h s) (outState p ell hell h s) (upState p ell σ h s)
    (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s)) hc.1 hc.2.1 hc.2.2
  rw [incidence_dictionary p ell hell σ h ((ContinuedUP.strict_subset_closed σ) hs).2] at he
  exact he

end RWZ.QNMFloquetResiduePhysical
