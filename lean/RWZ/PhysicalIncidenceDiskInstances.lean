import RWZ.PhysicalIncidenceDiskCauchy

namespace RWZ.PhysicalIncidenceDisk
open Set Metric

/-- Whole good-frequency disks of radius 1/32, with bounded imaginary
center shifts. Both actual banks have the SAME uniform upper constant. -/
theorem good_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ b : ℝ, |b| ≤ B → ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
        DiskControl p ell hell M n (1/8) b (1/32) B σ :=
  actual_disk_control p ell hell (1/8) (1/32) B (by norm_num) hB (by norm_num) (by norm_num)

/-- Whole quarter-lattice disks of radius 1/8. This is analytic/bounded
physical continuation, not a statement that the center is a QNM root. -/
theorem quarter_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ b : ℝ, |b| ≤ B → ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
        DiskControl p ell hell M n (1/4) b (1/8) B σ :=
  actual_disk_control p ell hell (1/4) (1/8) B (by norm_num) hB (by norm_num) (by norm_num)

/-- The usual log(3)/(4*pi) model shift is covered by a fixed whole disk.
Only the model-frequency location is used; no zero/simplicity is inferred. -/
theorem qnm_model_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
        DiskControl p ell hell M n (1/4) (-horizonDiskModelShift) (1/8) horizonDiskModelShift σ := by
  obtain ⟨M,hM,N0,h⟩ := quarter_disk_control p ell hell horizonDiskModelShift
    horizon_disk_bounds_model_shift_nonnegative
  exact ⟨M,hM,N0,fun n hn σ hσ => h n hn (-horizonDiskModelShift)
    (by rw [abs_neg,abs_of_nonneg horizon_disk_bounds_model_shift_nonnegative]) σ hσ⟩

/-- Readable constants in the quarter-disk Cauchy consumer: M/r=8M at
the center, and 2M/r=16M throughout radius 1/16. -/
theorem quarter_cauchy_constants (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {M : ℝ} {n : ℕ} {b B σ : ℝ}
    (h : DiskControl p ell hell M n (1/4) b (1/8) B σ) :
    ‖deriv (diskA p ell hell n (1/4) (1/8) B σ) (horizonDiskCenter n (1/4) b)‖ ≤ 8*M ∧
    ∀ s ∈ closedBall (horizonDiskCenter n (1/4) b) (1/16),
      ‖deriv (diskA p ell hell n (1/4) (1/8) B σ) s‖ ≤ 16*M := by
  constructor
  · convert h.2.2.2.1 using 1; ring
  · intro s hs
    have hs' : s ∈ closedBall (horizonDiskCenter n (1/4) b) ((1/8:ℝ)/2) := by
      norm_num at *
      exact hs
    convert h.2.2.2.2.1 s hs' using 1; ring

theorem good_cauchy_constants (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {M : ℝ} {n : ℕ} {b B σ : ℝ}
    (h : DiskControl p ell hell M n (1/8) b (1/32) B σ) :
    ‖deriv (diskA p ell hell n (1/8) (1/32) B σ) (horizonDiskCenter n (1/8) b)‖ ≤ 32*M ∧
    ∀ s ∈ closedBall (horizonDiskCenter n (1/8) b) (1/64),
      ‖deriv (diskA p ell hell n (1/8) (1/32) B σ) s‖ ≤ 64*M := by
  constructor
  · convert h.2.2.2.1 using 1; ring
  · intro s hs
    have hs' : s ∈ closedBall (horizonDiskCenter n (1/8) b) ((1/32:ℝ)/2) := by
      norm_num at *
      exact hs
    convert h.2.2.2.2.1 s hs' using 1; ring

end RWZ.PhysicalIncidenceDisk

#print axioms RWZ.PhysicalIncidenceDisk.good_disk_control
#print axioms RWZ.PhysicalIncidenceDisk.qnm_model_disk_control
