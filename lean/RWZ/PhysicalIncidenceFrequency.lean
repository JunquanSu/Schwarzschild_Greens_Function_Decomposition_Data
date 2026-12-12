import RWZ.PhysicalIncidenceCanonical

namespace RWZ.PhysicalIncidence
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem fullW_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (ContinuedUP.fullW p ell hell σ) (rayDampingDomain σ) := by
  have he : ContinuedUP.fullW p ell hell σ = fun s => RWZ.wronskian
      ((ContinuedUP.incoming p ell hell s).value 0) (deriv (ContinuedUP.incoming p ell hell s).value 0)
      (ContinuedUP.value p ell σ s 0) (ContinuedUP.first p ell σ s 0) :=
    funext (fun s => ContinuedUP.fullW_at p ell hell σ s 0)
  rw [he]
  intro s hs
  have hh := H_rows_strict_analytic p ell hell 0 σ hs
  exact (hh.1.mul (ContinuedUP.first_strict_analytic p ell hell hσ 0 s hs)).sub
    ((ContinuedUP.value_strict_analytic p ell hell hσ 0 s hs).mul hh.2)

theorem Ainc_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (Ainc p ell hell σ) (rayDampingDomain σ) := by
  intro s hs
  exact (fullW_strict_analytic p ell hell hσ s hs).div (by fun_prop)
    (mul_ne_zero (by norm_num) ((ContinuedUP.strict_subset_closed σ) hs).2)

theorem Aref_strict_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticOnNhd ℂ (Aref p ell hell σ) (rayDampingDomain σ) := by
  intro s hs
  have hm : -s ∈ rayDampingDomain (-σ) := by
    change 0 < (damping (-s) (-σ)).re
    rwa [RightJost.opposite_damping]
  have hd := (ContinuedUP.value_strict_analytic p ell hell (RightJost.opposite_direction hσ)
    0 (-s) hm).comp (f:=fun t : ℂ => -t) analyticAt_id.neg
  have hdp := (ContinuedUP.first_strict_analytic p ell hell (RightJost.opposite_direction hσ)
    0 (-s) hm).comp (f:=fun t : ℂ => -t) analyticAt_id.neg
  have hh := H_rows_strict_analytic p ell hell 0 σ hs
  exact ((hd.mul hh.2).sub (hh.1.mul hdp)).div (by fun_prop)
    (mul_ne_zero (by norm_num) ((ContinuedUP.strict_subset_closed σ) hs).2)

theorem fullW_closed_continuous_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hn : HorizonNonresonant s) :
    ContinuousWithinAt (ContinuedUP.fullW p ell hell σ) (closedRayDamping σ) s := by
  have he : ContinuedUP.fullW p ell hell σ = fun t => RWZ.wronskian
      ((ContinuedUP.incoming p ell hell t).value 0) (deriv (ContinuedUP.incoming p ell hell t).value 0)
      (ContinuedUP.value p ell σ t 0) (ContinuedUP.first p ell σ t 0) :=
    funext (fun t => ContinuedUP.fullW_at p ell hell σ t 0)
  rw [he]
  have hh := H_rows_continuous p ell hell 0 hn
  have hu := ContinuedUP.state_closed_continuous p ell hell hσ 0 s ⟨hd,hs⟩
  exact (hh.1.continuousWithinAt.mul hu.snd).sub (hu.fst.mul hh.2.continuousWithinAt)

/-- Closed-bank ordinary continuity is at NONRESONANT limiting points.
At a canonical lattice pole no assigned center value is inferred. -/
theorem coefficients_closed_continuous_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hn : HorizonNonresonant s) :
    ContinuousWithinAt (Ainc p ell hell σ) (closedRayDamping σ) s ∧
      ContinuousWithinAt (Aref p ell hell σ) (closedRayDamping σ) s := by
  have hden : ContinuousWithinAt (fun t : ℂ => -2*t) (closedRayDamping σ) s :=
    (by fun_prop : Continuous (fun t : ℂ => -2*t)).continuousWithinAt
  have hden0 : (-2:ℂ)*s ≠ 0 := mul_ne_zero (by norm_num) hs
  constructor
  · exact (fullW_closed_continuous_at p ell hell hσ hs hd hn).div hden hden0
  · have hDall := (ContinuedUP.state_closed_continuous p ell hell (RightJost.opposite_direction hσ) 0).comp
      continuous_neg.continuousOn (s:=closedRayDamping σ) (by
        intro t ht
        exact ⟨by rw [RightJost.opposite_damping]; exact ht.1,neg_ne_zero.mpr ht.2⟩)
    have hD := hDall s ⟨hd,hs⟩
    have hh := H_rows_continuous p ell hell 0 hn
    exact ((hD.fst.mul hh.2.continuousWithinAt).sub
      (hh.1.continuousWithinAt.mul hD.snd)).div hden hden0

theorem coefficients_strict_boundary_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hn : HorizonNonresonant s) :
    Tendsto (fun t => (Ainc p ell hell σ t,Aref p ell hell σ t))
      (𝓝[rayDampingDomain σ] s) (𝓝 (Ainc p ell hell σ s,Aref p ell hell σ s)) := by
  have hc := coefficients_closed_continuous_at p ell hell hσ hs hd hn
  exact ((hc.1.prodMk hc.2).mono (ContinuedUP.strict_subset_closed σ)).tendsto

theorem coefficients_lateral_sequence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hn : HorizonNonresonant s) :
    Tendsto (fun n => (Ainc p ell hell σ (strictApproach σ s n),
        Aref p ell hell σ (strictApproach σ s n))) atTop
      (𝓝 (Ainc p ell hell σ s,Aref p ell hell σ s)) := by
  have ht : Tendsto (strictApproach σ s) atTop (𝓝[rayDampingDomain σ] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨strict_approach_tendsto σ s,
      Eventually.of_forall (strict_approach_mem hσ hd)⟩
  exact (coefficients_strict_boundary_limit p ell hell hσ hs hd hn).comp ht

theorem coefficients_physical_closed_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0) (hre : 0 ≤ s.re)
    (hd : 0 ≤ (damping s σ).re) :
    ContinuousWithinAt (Ainc p ell hell σ) (closedRayDamping σ) s ∧
      ContinuousWithinAt (Aref p ell hell σ) (closedRayDamping σ) s :=
  coefficients_closed_continuous_at p ell hell hσ hs hd (ClosedContinuation.closed_nonresonant s hre)

end RWZ.PhysicalIncidence

#print axioms RWZ.PhysicalIncidence.Ainc_strict_analytic
#print axioms RWZ.PhysicalIncidence.Aref_strict_analytic
#print axioms RWZ.PhysicalIncidence.coefficients_closed_continuous_at
#print axioms RWZ.PhysicalIncidence.coefficients_lateral_sequence
