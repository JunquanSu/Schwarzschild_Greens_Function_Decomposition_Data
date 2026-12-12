import RWZ.PhysicalQNMContourFrequency

namespace RWZ.PhysicalQNMContour
open Complex Real Set Filter Metric ExteriorJost PhysicalQNMZeros
open scoped Topology

/-- Actual +source kernel residue, including the time factor and the
proved d/dk=-i*d/ds normalization. Numerator nodes are permitted. -/
noncomputable def sourceResidueK (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y : ℝ) : ℂ :=
  Complex.exp (-Complex.I*kPole ell hell n*(T:ℂ))*
    (ContinuedUP.incoming p ell hell (sPole ell hell n)).value (min X Y)*
    ContinuedUP.value p ell 1 (sPole ell hell n) (max X Y)/
      (-Complex.I*deriv (ContinuedUP.fullW p ell hell 1) (sPole ell hell n))

theorem actual_source_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (T X Y : ℝ) :
    kNumerator p ell hell T X Y (kPole ell hell n)/deriv (kDen p ell hell) (kPole ell hell n)=
      sourceResidueK p ell hell n T X Y := by
  rw [actual_den_derivative p ell hell n hf]
  dsimp [kNumerator,sourceResidueK]
  rw [←sPole_eq_neg_I_kPole ell hell n]

/-- At the ACTUAL selected high-QNM zero the actual frequency-circle
integral is its physical source residue. All simple/holomorphic inputs are
proved from actual root facts, not supplied as desired residue estimates. -/
theorem actual_root_circle (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (T X Y : ℝ) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ r : ℝ,0<r → r<R0 →
      (∀ z ∈ sphere (kPole ell hell n) r,kDen p ell hell z≠0) ∧
      CircleIntegrable (integrand p ell hell T X Y) (kPole ell hell n) r ∧
        (∮ z in C(kPole ell hell n,r),integrand p ell hell T X Y z)=
          (2*Real.pi*Complex.I)*sourceResidueK p ell hell n T X Y := by
  obtain ⟨hN,hW,hW0,hW1⟩ := actual_k_analytic_data p ell hell n hf T X Y
  obtain ⟨R0,hR0,hcircle⟩ := analytic_simple_circle hN hW hW0 hW1
  refine ⟨R0,hR0,?_⟩
  intro r hr hrr
  have hc := hcircle r hr hrr
  refine ⟨hc.1,?_,?_⟩
  · have he : integrand p ell hell T X Y =
        fun z => kNumerator p ell hell T X Y z/kDen p ell hell z :=
      funext (integrand_quotient p ell hell T X Y)
    rw [he]
    exact hc.2.1
  · simp only [integrand_quotient]
    rw [hc.2.2]
    calc
      _ = (2*Real.pi*Complex.I)*(kNumerator p ell hell T X Y (kPole ell hell n)/
          deriv (kDen p ell hell) (kPole ell hell n)) := by ring
      _ = _ := by rw [actual_source_dictionary p ell hell n hf T X Y]

/-- No matching/error/root/simple-denominator premise remains. BOTH
parities use the same actual selected frequencies; polar simplicity is
transported by the proved strict-bank full-W identity. -/
theorem actual_high_qnm_circles (ell : ℕ) (hell : 2≤ell) :
    ∃ N0 : ℕ,∀ n : ℕ,N0≤n → ∀ (p : Parity) (T X Y : ℝ),
      ∃ R0 : ℝ,0<R0 ∧ ∀ r : ℝ,0<r → r<R0 →
        (∀ z ∈ sphere (kPole ell hell n) r,kDen p ell hell z≠0) ∧
        CircleIntegrable (integrand p ell hell T X Y) (kPole ell hell n) r ∧
          (∮ z in C(kPole ell hell n,r),integrand p ell hell T X Y z)=
            (2*Real.pi*Complex.I)*sourceResidueK p ell hell n T X Y := by
  obtain ⟨N0,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun n hn p T X Y => actual_root_circle p ell hell n (hroots n hn) T X Y⟩

end RWZ.PhysicalQNMContour
