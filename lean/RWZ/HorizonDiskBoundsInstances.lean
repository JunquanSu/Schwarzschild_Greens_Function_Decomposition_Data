import RWZ.HorizonDiskBounds

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Printed physical two-row conclusion used by the two disk families.
X is FIXED in each analytic assertion; the norm bound is uniform in s. -/
def HorizonDiskRowsBound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (C : ℝ) (n : ℕ) (a b r X : ℝ) : Prop :=
  AnalyticOnNhd ℂ (fun s => canonicalHorizon (horizonArcExpansion p ell hell) s X)
    (closedBall (horizonDiskCenter n a b) r) ∧
  AnalyticOnNhd ℂ (fun s => deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s)
    (closedBall (horizonDiskCenter n a b) r) ∧
  ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n a b) r →
    ‖canonicalHorizon (horizonArcExpansion p ell hell) s X‖ ≤ C*Real.exp (((n:ℝ)/2+a+r)*|X|) ∧
    ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s‖ ≤ C*Real.exp (((n:ℝ)/2+a+r)*|X|)

/-- The requested radius1/32 about the negative good-circle center,
uniform also for all imaginary center shifts |b|<=B. -/
theorem horizon_disk_bounds_good (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B → ∀ X : ℝ,
      HorizonDiskRowsBound p ell hell C n (1/8) b (1/32) X :=
  horizon_disk_bounds_disk_rows p ell hell (1/8) (1/32) B
    (by norm_num) hB (by norm_num) (by norm_num)

/-- The requested radius1/8 about the negative quarter-lattice center.
This is a frequency-domain result, not a QNM zero assertion. -/
theorem horizon_disk_bounds_quarter (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B → ∀ X : ℝ,
      HorizonDiskRowsBound p ell hell C n (1/4) b (1/8) X :=
  horizon_disk_bounds_disk_rows p ell hell (1/4) (1/8) B
    (by norm_num) hB (by norm_num) (by norm_num)

theorem horizon_disk_bounds_good_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B →
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n (1/8) b) (1/32) →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ horizonDiskCollarConstant K (B+1/32) :=
  horizon_disk_bounds_disk_collar p ell hell (1/8) (1/32) B
    (by norm_num) hB (by norm_num) (by norm_num)

theorem horizon_disk_bounds_quarter_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ b : ℝ, |b| ≤ B →
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n (1/4) b) (1/8) →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ horizonDiskCollarConstant K (B+1/8) :=
  horizon_disk_bounds_disk_collar p ell hell (1/4) (1/8) B
    (by norm_num) hB (by norm_num) (by norm_num)

noncomputable def horizonDiskModelShift : ℝ := Real.log 3/(4*Real.pi)

theorem horizon_disk_bounds_model_shift_nonnegative : 0 ≤ horizonDiskModelShift :=
  div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)

/-- Model frequency dictionary only: k=kappa-i(n/2+1/4), s=-ik.
No theorem here says that this model point is a root of a connection. -/
theorem horizon_disk_bounds_model_frequency (n : ℕ) :
    Complex.I*horizonDiskCenter n (1/4) (-horizonDiskModelShift) =
      (horizonDiskModelShift:ℂ)-Complex.I*(((n:ℝ)/2+1/4:ℝ):ℂ) := by
  apply Complex.ext <;> simp [horizonDiskCenter,Complex.mul_re,Complex.mul_im]

theorem horizon_disk_bounds_qnm_model (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ X : ℝ,
      HorizonDiskRowsBound p ell hell C n (1/4) (-horizonDiskModelShift) (1/8) X := by
  obtain ⟨C,hC,N0,hb⟩ := horizon_disk_bounds_quarter p ell hell horizonDiskModelShift
    horizon_disk_bounds_model_shift_nonnegative
  exact ⟨C,hC,N0,fun n hn X => hb n hn (-horizonDiskModelShift)
    (by rw [abs_neg,abs_of_nonneg horizon_disk_bounds_model_shift_nonnegative]) X⟩

end RWZ
