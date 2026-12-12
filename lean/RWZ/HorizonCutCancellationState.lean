import RWZ.HorizonCutCancellationClearing

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

noncomputable def latticePoint (N : ℕ) : ℂ := -(N:ℂ)/2

noncomputable def clearedValue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  clearPole (fun t => (ContinuedUP.incoming p ell hell t).value X) (latticePoint N) s
noncomputable def clearedFirst (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  clearPole (fun t => deriv (ContinuedUP.incoming p ell hell t).value X) (latticePoint N) s

theorem actual_rows_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) (X : ℝ) :
    MeromorphicAt (fun s => (ContinuedUP.incoming p ell hell s).value X) (latticePoint N) ∧
    MeromorphicAt (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) (latticePoint N) := by
  have hn : (0:ℝ)<(N:ℝ)/2 := by positivity
  have h := FrequencyContourMeromorphic.actual_horizon_rows_meromorphic p ell hell hn X
  simpa only [latticePoint,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,neg_div] using h

theorem actual_value_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) (X : ℝ) :
    Tendsto (fun s => (s-latticePoint N)*(ContinuedUP.incoming p ell hell s).value X)
      (𝓝[≠] (latticePoint N))
      (𝓝 (horizonModeCoefficient p ell N*(ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X)) := by
  have h := HorizonObstructionParity.actual_incoming_residue p ell hell N hN X
  have hp := (continuous_fst.tendsto _).comp h
  simpa only [latticePoint,neg_div,sub_neg_eq_add,Function.comp_def,Prod.smul_mk,smul_eq_mul] using hp

theorem actual_first_residue (p : Parity) (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) (X : ℝ) :
    Tendsto (fun s => (s-latticePoint N)*deriv (ContinuedUP.incoming p ell hell s).value X)
      (𝓝[≠] (latticePoint N))
      (𝓝 (horizonModeCoefficient p ell N*deriv (ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X)) := by
  have h := HorizonObstructionParity.actual_incoming_residue p ell hell N hN X
  have hp := (continuous_snd.tendsto _).comp h
  simpa only [latticePoint,neg_div,sub_neg_eq_add,Function.comp_def,Prod.smul_mk,smul_eq_mul] using hp

/-- Correctly filled ACTUAL pole-cleared rows are analytic with exactly
the genuine two-row residue at their center. No nonzero premise. -/
theorem actual_cleared_rows_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (X : ℝ) :
    AnalyticAt ℂ (fun s => clearedValue p ell hell N s X) (latticePoint N) ∧
    AnalyticAt ℂ (fun s => clearedFirst p ell hell N s X) (latticePoint N) :=
  ⟨clearPole_analytic (actual_rows_meromorphic p ell hell N hN X).1 (actual_value_residue p ell hell N hN X),
    clearPole_analytic (actual_rows_meromorphic p ell hell N hN X).2 (actual_first_residue p ell hell N hN X)⟩

theorem actual_cleared_rows_center (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (X : ℝ) :
    clearedValue p ell hell N (latticePoint N) X=
        horizonModeCoefficient p ell N*(ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X ∧
    clearedFirst p ell hell N (latticePoint N) X=
        horizonModeCoefficient p ell N*deriv (ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X :=
  ⟨clearPole_value (actual_rows_meromorphic p ell hell N hN X).1 (actual_value_residue p ell hell N hN X),
    clearPole_value (actual_rows_meromorphic p ell hell N hN X).2 (actual_first_residue p ell hell N hN X)⟩

theorem actual_cleared_rows_off_point (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) {s : ℂ} (hs : s≠latticePoint N) (X : ℝ) :
    clearedValue p ell hell N s X=(s-latticePoint N)*(ContinuedUP.incoming p ell hell s).value X ∧
    clearedFirst p ell hell N s X=(s-latticePoint N)*deriv (ContinuedUP.incoming p ell hell s).value X :=
  ⟨clearPole_off_point _ _ hs,clearPole_off_point _ _ hs⟩

end RWZ.HorizonCutCancellation
