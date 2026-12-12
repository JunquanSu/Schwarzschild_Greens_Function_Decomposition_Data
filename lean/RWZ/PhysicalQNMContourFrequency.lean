import RWZ.PhysicalQNMZerosPhysical
import RWZ.RegularizedIncidenceParityOverlap
import RWZ.PhysicalQNMContourCircle

namespace RWZ.PhysicalQNMContour
open Complex Real Set Filter Metric ExteriorJost PhysicalQNMZeros
open scoped Topology

noncomputable def kDen (p : Parity) (ell : ℕ) (hell : 2≤ell) (k : ℂ) : ℂ :=
  ContinuedUP.fullW p ell hell 1 (-Complex.I*k)

noncomputable def kNumerator (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-Complex.I*k*(T:ℂ))*
    (ContinuedUP.incoming p ell hell (-Complex.I*k)).value (min X Y)*
    ContinuedUP.value p ell 1 (-Complex.I*k) (max X Y)

noncomputable def integrand (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-Complex.I*k*(T:ℂ))*ContinuedUP.green p ell hell 1 (-Complex.I*k) X Y

theorem integrand_quotient (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) (k : ℂ) :
    integrand p ell hell T X Y k=kNumerator p ell hell T X Y k/kDen p ell hell k := by
  dsimp [integrand,kNumerator,kDen]
  rw [ContinuedUP.green_quotient]
  ring

theorem actual_den_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    deriv (kDen p ell hell) (kPole ell hell n)=
      -Complex.I*deriv (ContinuedUP.fullW p ell hell 1) (sPole ell hell n) := by
  have hb : sPole ell hell n ∈ rayDampingDomain 1 := by
    simpa [rayDampingDomain,damping,speed,Complex.mul_re] using hf.plus_bank
  have hw := (PhysicalIncidence.fullW_strict_analytic p ell hell (Or.inl rfl)
    _ hb).differentiableAt.hasDerivAt
  have he : -Complex.I*kPole ell hell n=sPole ell hell n := (sPole_eq_neg_I_kPole ell hell n).symm
  have hw0 : HasDerivAt (ContinuedUP.fullW p ell hell 1)
      (deriv (ContinuedUP.fullW p ell hell 1) (sPole ell hell n)) (-Complex.I*kPole ell hell n) := by
    rwa [he]
  have h := hw0.comp (kPole ell hell n) ((hasDerivAt_id _).const_mul (-Complex.I))
  have hd := h.deriv
  change deriv (kDen p ell hell) (kPole ell hell n)=_ at hd
  rw [hd]
  ring

private theorem root_source_data (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    ContinuedUP.fullW p ell hell 1 (sPole ell hell n)=0 ∧
      deriv (ContinuedUP.fullW p ell hell 1) (sPole ell hell n)≠0 := by
  cases p with
  | axial => exact ⟨hf.wronskian_zero,hf.wronskian_simple⟩
  | polar =>
    have hb : sPole ell hell n ∈ rayDampingDomain 1 := by
      simpa [rayDampingDomain,damping,speed,Complex.mul_re] using hf.plus_bank
    have he : ContinuedUP.fullW .polar ell hell 1 =ᶠ[𝓝 (sPole ell hell n)]
        ContinuedUP.fullW .axial ell hell 1 := by
      filter_upwards [(ray_damping_domain_open 1).mem_nhds hb] with s hs
      exact RegularizedIncidenceParity.actual_W_strict_parity ell hell (Or.inl rfl) hs
    refine ⟨(RegularizedIncidenceParity.actual_W_strict_parity ell hell (Or.inl rfl) hb).trans
      hf.wronskian_zero,?_⟩
    rw [he.deriv_eq]
    exact hf.wronskian_simple

theorem actual_k_analytic_data (p : Parity) (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (T X Y : ℝ) :
    AnalyticAt ℂ (kNumerator p ell hell T X Y) (kPole ell hell n) ∧
      AnalyticAt ℂ (kDen p ell hell) (kPole ell hell n) ∧
      kDen p ell hell (kPole ell hell n)=0 ∧ deriv (kDen p ell hell) (kPole ell hell n)≠0 := by
  have hb : sPole ell hell n ∈ rayDampingDomain 1 := by
    simpa [rayDampingDomain,damping,speed,Complex.mul_re] using hf.plus_bank
  have he : -Complex.I*kPole ell hell n=sPole ell hell n := (sPole_eq_neg_I_kPole ell hell n).symm
  have hc : AnalyticAt ℂ (fun k : ℂ => -Complex.I*k) (kPole ell hell n) := by fun_prop
  have hh := (PhysicalIncidence.H_rows_strict_analytic p ell hell (min X Y) 1 hb).1.comp_of_eq hc he
  have hu := (ContinuedUP.value_strict_analytic p ell hell (Or.inl rfl) (max X Y) _ hb).comp_of_eq hc he
  have hW := (PhysicalIncidence.fullW_strict_analytic p ell hell (Or.inl rfl) _ hb).comp_of_eq hc he
  refine ⟨((by fun_prop : AnalyticAt ℂ (fun k : ℂ => Complex.exp (-Complex.I*k*(T:ℂ)))
    (kPole ell hell n)).mul hh).mul hu,hW,?_,?_⟩
  · simpa only [kDen,he] using (root_source_data p ell hell n hf).1
  · rw [actual_den_derivative p ell hell n hf]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (root_source_data p ell hell n hf).2

end RWZ.PhysicalQNMContour
