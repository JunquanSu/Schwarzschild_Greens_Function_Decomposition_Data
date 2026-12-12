import RWZ.QNMFloquetResiduePhysicalAnalytic

namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost
open scoped Topology

/-- Actual connection at an incidence zero, for both normalized rows. -/
theorem root_connection (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0) :
    inState p ell hell h s=PhysicalIncidence.Aref p ell hell σ s • upState p ell σ h s := by
  have hc := PhysicalIncidence.connection_rows p ell hell hσ
    ((ContinuedUP.strict_subset_closed σ) hs).2 hs.le (-h)
  rw [hz,zero_mul,zero_add] at hc
  rw [in_dictionary]
  apply Prod.ext
  · exact hc.1
  · simp only [upState,Prod.smul_snd,Prod.snd,smul_eq_mul]
    rw [hc.2]
    ring

/-- The coefficient reciprocal is DERIVED at the physical root. It is not
an identity of the two coefficient functions away from a QNM. -/
theorem root_reciprocal (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0) :
    coefficient p ell hell σ h s*PhysicalIncidence.Aref p ell hell σ s=1 := by
  have hd := (physical_columns p ell hell hs h hh).1
  have hc := congrArg (fun v => horizonStateDet (outState p ell hell h s) v)
    (root_connection p ell hell hσ hs h hz)
  simp only [horizonStateDet,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hd hc
  simp only [coefficient,horizonStateDet]
  linear_combination (-1/2:ℂ)*hc+(-1/2:ℂ)*hd

theorem coefficient_nonzero_at_root (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0) : coefficient p ell hell σ h s≠0 := by
  intro he
  have hr := root_reciprocal p ell hell hσ hs h hh hz
  rw [he,zero_mul] at hr
  exact zero_ne_one hr

/-- Actual simple incidence zero implies an actual simple monodromy zero.
No kappa-derivative or matching premise is supplied. -/
theorem simple_monodromy_zero (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0)
    (hd : deriv (PhysicalIncidence.Ainc p ell hell σ) s≠0) :
    kappa p ell σ h s=0 ∧ deriv (kappa p ell σ h) s≠0 := by
  constructor
  · rw [physical_factorization p ell hell hs h hh,hz,mul_zero]
  · rw [kappa_derivative p ell hell hσ hs h hh hz]
    exact QNMFloquetResidue.derivative_product_nonzero (gap_nonzero hs)
      (coefficient_nonzero_at_root p ell hell hσ hs h hh hz) hd

/-- Derivative normalization of actual source W at an actual incidence zero. -/
theorem source_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0) :
    deriv (ContinuedUP.fullW p ell hell σ) s=(-2*s)*deriv (PhysicalIncidence.Ainc p ell hell σ) s := by
  have hw := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ
    ((ContinuedUP.strict_subset_closed σ) hs).2).mp hz
  have hd := PhysicalIncidence.Ainc_derivative p ell hell hσ hs
  rw [hw,zero_div,add_zero] at hd
  rw [hd]
  field_simp [((ContinuedUP.strict_subset_closed σ) hs).2]

/-- Physical full-W simple-zero guards, rather than any supplied kappa'
nonvanishing or artificial root facts. -/
theorem fullW_simple_to_incidence (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ)
    (hz : ContinuedUP.fullW p ell hell σ s=0)
    (hd : deriv (ContinuedUP.fullW p ell hell σ) s≠0) :
    PhysicalIncidence.Ainc p ell hell σ s=0 ∧ deriv (PhysicalIncidence.Ainc p ell hell σ) s≠0 := by
  have ha := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ
    ((ContinuedUP.strict_subset_closed σ) hs).2).mpr hz
  refine ⟨ha,?_⟩
  intro he
  exact hd (by rw [source_derivative p ell hell hσ hs ha,he,mul_zero])

end RWZ.QNMFloquetResiduePhysical
