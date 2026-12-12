import RWZ.HorizonCutCancellationKernel
import RWZ.HorizonCutCancellationNontrivial

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

noncomputable def clearedNumerator (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ)
    (N : ℕ) (s : ℂ) (X Y : ℝ) : ℂ :=
  clearedValue p ell hell N s (min X Y)*(bankDerivativeUPState p ell σ s (max X Y)).1

theorem actual_numerator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => clearedNumerator p ell hell σ N s X Y) (latticePoint N) :=
  (actual_cleared_rows_analytic p ell hell N hN (min X Y)).1.mul
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (actual_UP_analytic p ell hell hσ N hN (max X Y)))

/-- Existence,not universal nonvanishing at every spatial pair. Actual
nodes may cancel a scalar Green pole for particular fixed X,Y. -/
theorem actual_numerator_nonzero_some (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell) :
    ∃ X Y : ℝ,clearedNumerator p ell hell σ N (latticePoint N) X Y≠0 := by
  have hc : horizonModeCoefficient p ell N≠0 := by
    intro hz
    exact hne ((HorizonObstructionParity.actual_both_parities_zero_iff p ell hell N hN).mp hz).2
  obtain ⟨X,hX⟩ := HorizonObstructionParity.positive_companion_nontrivial p ell hell N hN
  obtain ⟨Y,hXY,hY⟩ := actual_UP_nonzero_right p ell hell hσ N hN X
  refine ⟨X,Y,?_⟩
  unfold clearedNumerator
  rw [min_eq_left hXY,max_eq_right hXY,(actual_cleared_rows_center p ell hell N hN X).1,
    actual_UP_center p ell hell hσ N hN Y]
  exact mul_ne_zero (mul_ne_zero hc hX) hY

/-- A genuine remaining zero of the reduced physical W forces a Green
pole for SOME actual source/observer. No desired W estimate is assumed;
this is the zero-case implication in the final physical iff. -/
theorem actual_zero_incidence_no_finite_limit (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell)
    (hzero : reducedW p ell hell σ N=0) :
    ∃ X Y : ℝ,¬∃ a : ℂ,Tendsto (fun s => FrequencyContourMeromorphic.germGreen p ell hell σ s X Y)
      (𝓝[≠] (latticePoint N)) (𝓝 a) := by
  obtain ⟨X,Y,hnum⟩ := actual_numerator_nonzero_some p ell hell hσ N hN hne
  refine ⟨X,Y,?_⟩
  rintro ⟨a,ha⟩
  have hwc : clearedW p ell hell σ N (latticePoint N)=0 := by
    rw [actual_cleared_W_center p ell hell hσ N hN,hzero,mul_zero]
  have hwl : Tendsto (clearedW p ell hell σ N) (𝓝[≠] (latticePoint N)) (𝓝 0) := by
    rw [←hwc]
    exact (actual_cleared_W_analytic p ell hell hσ N hN).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnt := (actual_numerator_analytic p ell hell hσ N hN X Y).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={latticePoint N}ᶜ))
  have hWiso : ∀ᶠ s in 𝓝[≠] (latticePoint N),FrequencyContourMeromorphic.germW p ell hell σ s≠0 := by
    rw [lattice_real_coordinate]
    exact FrequencyContourMeromorphic.actual_germW_isolated p ell hell hσ (by positivity)
  have heq : (fun s => clearedW p ell hell σ N s*FrequencyContourMeromorphic.germGreen p ell hell σ s X Y)
      =ᶠ[𝓝[≠] (latticePoint N)] (fun s => clearedNumerator p ell hell σ N s X Y) := by
    filter_upwards [hWiso,self_mem_nhdsWithin] with s hs hnep
    have hw : clearedW p ell hell σ N s≠0 := by
      rw [actual_cleared_W_off_point p ell hell σ N hnep]
      exact mul_ne_zero (sub_ne_zero.mpr hnep) hs
    rw [←actual_kernel_punctured_eq p ell hell σ N hnep X Y]
    change clearedW p ell hell σ N s*(clearedNumerator p ell hell σ N s X Y/clearedW p ell hell σ N s)=_
    exact mul_div_cancel₀ _ hw
  have hz := (hwl.mul ha).congr' heq
  simp only [zero_mul] at hz
  exact hnum (tendsto_nhds_unique hnt hz)

end RWZ.HorizonCutCancellation
