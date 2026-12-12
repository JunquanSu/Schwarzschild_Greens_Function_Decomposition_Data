import RWZ.HorizonDiskBoundsPhysical
import RWZ.HorizonDiskBoundsAnalytic
import RWZ.HorizonDiskBoundsGeometry

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual parameter holomorphy on a CLOSED disk (hence in a neighborhood
of each of its points), at a FIXED arbitrary real observer. -/
theorem horizon_disk_bounds_disk_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (a b r : ℝ) (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => canonicalHorizon (horizonArcExpansion p ell hell) s X)
      (closedBall (horizonDiskCenter n a b) r) ∧
    AnalyticOnNhd ℂ (fun s => deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s)
      (closedBall (horizonDiskCenter n a b) r) := by
  have ht (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n a b) r) :=
    (horizon_disk_bounds_disk_clearance n a b r |b| ha ha' le_rfl s hs).1
  have hsn (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n a b) r) :
      Real.sin (2*Real.pi*s.re) ≠ 0 := by
    intro he; have hh := ht s hs; rw [he,abs_zero] at hh; norm_num at hh
  exact ⟨fun s hs => (horizon_disk_bounds_canonical_rows_analytic _ X s (hsn s hs)).1,
    fun s hs => (horizon_disk_bounds_canonical_rows_analytic _ X s (hsn s hs)).2⟩

/-- The frequency threshold follows from the disk geometry and the actual
fixed-mode potential mass. No asymptotic/solution estimate is assumed. -/
theorem horizon_disk_bounds_size_threshold (Q : ℝ) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ s : ℂ,
      (n:ℝ)/2+1/16 ≤ ‖s‖ → 1 ≤ ‖s‖ ∧ 4*Q ≤ ‖s‖ := by
  obtain ⟨N0,hN⟩ := exists_nat_gt (2*max 1 (4*Q))
  refine ⟨N0,?_⟩
  intro n hn s hs
  have hnn : (N0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  constructor <;> linarith [le_max_left (1:ℝ) (4*Q),le_max_right (1:ℝ) (4*Q)]

/-- Uniform ACTUAL moving-collar states on the whole disk, with arbitrary
bounded imaginary shift. Constants are physical theorem outputs. -/
theorem horizon_disk_bounds_disk_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a r B : ℝ) (_hr : 0 ≤ r) (_hB : 0 ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B →
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n a b) r →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ horizonDiskCollarConstant K (B+r) := by
  obtain ⟨K,hK,hb⟩ := horizon_disk_bounds_physical_collar p ell hell (B+r)
  obtain ⟨N0,hN⟩ := horizon_disk_bounds_size_threshold (potentialMass (physicalPotential p ell))
  refine ⟨K,hK,N0,?_⟩
  intro n hn b hb' s hs
  obtain ⟨x,hx,hx',he,him,hneg,hsize⟩ := horizon_disk_bounds_disk_geometry n a b r B ha ha' hb' s hs
  have ht := hN n hn s hsize
  exact hb s hneg ht.1 ht.2 (horizon_disk_bounds_disk_clearance n a b r B ha ha' hb' s hs).1 him

/-- Uniform two-row ACTUAL state bound on a WHOLE fixed frequency disk.
The right side is independent of the point s inside the disk. The same
constant and index threshold work for every finite real observer X. -/
theorem horizon_disk_bounds_disk_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a r B : ℝ) (_hr : 0 ≤ r) (_hB : 0 ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B → ∀ X : ℝ,
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n a b) r →
      ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
        horizonDiskStateConstant K (B+r)*Real.exp (((n:ℝ)/2+a+r)*|X|) := by
  obtain ⟨K,hK,hb⟩ := horizon_disk_bounds_physical_finite p ell hell (B+r)
  obtain ⟨N0,hN⟩ := horizon_disk_bounds_size_threshold (potentialMass (physicalPotential p ell))
  refine ⟨K,hK,N0,?_⟩
  intro n hn b hb' X s hs
  obtain ⟨x,hx,hx',he,him,hneg,hsize⟩ := horizon_disk_bounds_disk_geometry n a b r B ha ha' hb' s hs
  have ht := hN n hn s hsize
  exact (hb s hneg ht.1 ht.2 (horizon_disk_bounds_disk_clearance n a b r B ha ha' hb' s hs).1 him X).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (horizon_disk_bounds_disk_realpart n a b r ha ha' s hs) (abs_nonneg X)))
      (horizon_disk_bounds_constants_positive K (B+r)).2.le)

/-- Fixed-X analytic functions and uniform separate value/derivative rows,
packaged for frequency Cauchy/matching consumers. -/
theorem horizon_disk_bounds_disk_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a r B : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B → ∀ X : ℝ,
      AnalyticOnNhd ℂ (fun s => canonicalHorizon (horizonArcExpansion p ell hell) s X)
        (closedBall (horizonDiskCenter n a b) r) ∧
      AnalyticOnNhd ℂ (fun s => deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s)
        (closedBall (horizonDiskCenter n a b) r) ∧
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n a b) r →
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s X‖ ≤ C*Real.exp (((n:ℝ)/2+a+r)*|X|) ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s‖ ≤ C*Real.exp (((n:ℝ)/2+a+r)*|X|) := by
  obtain ⟨K,hK,N0,hb⟩ := horizon_disk_bounds_disk_finite p ell hell a r B hr hB ha ha'
  refine ⟨horizonDiskStateConstant K (B+r),(horizon_disk_bounds_constants_positive K (B+r)).2,N0,?_⟩
  intro n hn b hb' X
  have haX := horizon_disk_bounds_disk_analytic p ell hell n a b r ha ha' X
  refine ⟨haX.1,haX.2,?_⟩
  intro s hs
  have ht := hb n hn b hb' X s hs
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht⟩

end RWZ
