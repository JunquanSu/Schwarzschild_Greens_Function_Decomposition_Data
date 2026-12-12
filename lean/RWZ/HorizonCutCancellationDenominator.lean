import RWZ.HorizonCutCancellationState

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

noncomputable def reducedW (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (N : ℕ) : ℂ :=
  wronskian ((ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value 0)
    (deriv (ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value 0)
    (ContinuedUP.value p ell σ (latticePoint N) 0) (ContinuedUP.first p ell σ (latticePoint N) 0)

noncomputable def clearedW (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  clearedValue p ell hell N s 0*(bankDerivativeUPState p ell σ s 0).2-
    (bankDerivativeUPState p ell σ s 0).1*clearedFirst p ell hell N s 0

theorem lattice_real_coordinate (N : ℕ) : latticePoint N=-(((N:ℝ)/2:ℝ):ℂ) := by
  simp [latticePoint,neg_div]

theorem actual_UP_center (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (X : ℝ) :
    bankDerivativeUPState p ell σ (latticePoint N) X=ContinuedUP.state p ell σ (latticePoint N) X := by
  apply bank_derivative_UP_overlap p ell hell hσ
  · rw [lattice_real_coordinate]
    exact FrequencyContourMeromorphic.nia_tilt_domain (by positivity) σ
  · unfold latticePoint
    exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hN.ne')) (by norm_num)
  · rw [latticePoint,HorizonObstructionParity.lattice_damping_zero]

theorem actual_UP_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (X : ℝ) :
    AnalyticAt ℂ (fun s => bankDerivativeUPState p ell σ s X) (latticePoint N) := by
  rw [lattice_real_coordinate]
  exact FrequencyContourMeromorphic.actual_UP_germ_analytic p ell hell hσ (by positivity) X

theorem actual_cleared_W_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) :
    AnalyticAt ℂ (clearedW p ell hell σ N) (latticePoint N) := by
  have hh := actual_cleared_rows_analytic p ell hell N hN 0
  have hu := actual_UP_analytic p ell hell hσ N hN 0
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hu
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hu
  exact (hh.1.mul h1).sub (h0.mul hh.2)

/-- Exact physical incidence left after the horizon pole is cleared.
Nonzero cN alone is insufficient to assert this center is nonzero. -/
theorem actual_cleared_W_center (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) :
    clearedW p ell hell σ N (latticePoint N)=horizonModeCoefficient p ell N*reducedW p ell hell σ N := by
  obtain ⟨h0,h1⟩ := actual_cleared_rows_center p ell hell N hN 0
  unfold clearedW reducedW wronskian
  rw [h0,h1,actual_UP_center p ell hell hσ N hN 0]
  change _=horizonModeCoefficient p ell N*
    ((ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value 0*(ContinuedUP.state p ell σ (latticePoint N) 0).2-
      (ContinuedUP.state p ell σ (latticePoint N) 0).1*deriv (ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value 0)
  ring

theorem actual_cleared_W_off_point (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ)
    (N : ℕ) {s : ℂ} (hs : s≠latticePoint N) :
    clearedW p ell hell σ N s=(s-latticePoint N)*FrequencyContourMeromorphic.germW p ell hell σ s := by
  unfold clearedW FrequencyContourMeromorphic.germW
  rw [(actual_cleared_rows_off_point p ell hell N hs 0).1,
    (actual_cleared_rows_off_point p ell hell N hs 0).2]
  ring

/-- Every non-AS horizon obstruction is nonzero on BOTH parities;
this only reduces the remaining test to the actual companion/UP W. -/
theorem actual_nonAS_cleared_W_nonzero_iff (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell) :
    clearedW p ell hell σ N (latticePoint N)≠0 ↔ reducedW p ell hell σ N≠0 := by
  have hc : horizonModeCoefficient p ell N≠0 := by
    intro hz
    exact hne ((HorizonObstructionParity.actual_both_parities_zero_iff p ell hell N hN).mp hz).2
  rw [actual_cleared_W_center p ell hell hσ N hN]
  exact mul_ne_zero_iff_left hc

end RWZ.HorizonCutCancellation
