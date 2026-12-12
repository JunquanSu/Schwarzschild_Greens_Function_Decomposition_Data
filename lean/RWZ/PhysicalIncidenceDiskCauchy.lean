import RWZ.PhysicalIncidenceDiskBounds
import RWZ.ZeroDisk

namespace RWZ.PhysicalIncidenceDisk
open Set Filter Metric GreenKernel
open scoped Topology

theorem center_cauchy {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hb : ∀ s ∈ closedBall c r, ‖f s‖ ≤ M) : ‖deriv f c‖ ≤ M/r := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.differentiableOn.diffContOnCl_ball (Subset.refl _))
  intro s hs
  exact hb s (sphere_subset_closedBall hs)

theorem inner_cauchy {f : ℂ → ℂ} {c z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (hb : ∀ s ∈ closedBall c r, ‖f s‖ ≤ M)
    (hz : z ∈ closedBall c (r/2)) : ‖deriv f z‖ ≤ 2*M/r := by
  have hrad : 2*(r/2)=r := by ring
  have hf' : DiffContOnCl ℂ f (ball c (2*(r/2))) := by
    rw [hrad]
    exact hf.differentiableOn.diffContOnCl_ball (Subset.refl _)
  have h := doubled_disk_derivative_bound (half_pos hr) hz hf'
    (by simpa only [hrad] using hb)
  calc
    _ ≤ M/(r/2) := h
    _ = _ := by ring

/-- Complete ACTUAL upper-bound packet. The geometry is fixed while s
varies. Overlap means original-bank damping, not the tilted collar domain.
These are upper bounds only: there is no small matching error or root. -/
def DiskControl (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (M : ℝ) (n : ℕ) (a b r B σ : ℝ) : Prop :=
  8*(width B r+1) ≤ scale n a ∧
  AnalyticOnNhd ℂ (diskA p ell hell n a r B σ) (closedBall (horizonDiskCenter n a b) r) ∧
  (∀ s ∈ closedBall (horizonDiskCenter n a b) r, ‖diskA p ell hell n a r B σ s‖ ≤ M) ∧
  ‖deriv (diskA p ell hell n a r B σ) (horizonDiskCenter n a b)‖ ≤ M/r ∧
  (∀ s ∈ closedBall (horizonDiskCenter n a b) (r/2),
    ‖deriv (diskA p ell hell n a r B σ) s‖ ≤ 2*M/r) ∧
  ∀ s ∈ closedBall (horizonDiskCenter n a b) r, 0 ≤ (ExteriorJost.damping s σ).re →
    diskA p ell hell n a r B σ s = PhysicalIncidence.Ainc p ell hell σ s

/-- Uniform constants and cutoff are derived from actual physical H and
collar rows. No desired disk state-bound is an input. -/
theorem actual_disk_control (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      ∀ b : ℝ, |b| ≤ B → ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
        DiskControl p ell hell M n a b r B σ := by
  obtain ⟨M,hM,N0,hU⟩ := actual_uniform_bound p ell hell a r B hr.le hB ha ha'
  refine ⟨M,hM,N0,?_⟩
  intro n hn b hb σ hσ
  have hR := (hU n hn).1
  have hu := (hU n hn).2 b hb σ hσ
  have hf := diskA_analytic p ell hell n a b r B hr.le hB hb ha ha' hσ hR
  exact ⟨hR,hf,hu,center_cauchy hr hf hu,
    fun _ hs => inner_cauchy hr hf hu hs,
    fun _ hs hd => diskA_eq_actual_overlap p ell hell hr.le hB hb hσ hR hs hd⟩

/-- Exactly the differentiability input hf in ZeroDisk's conditional
zero_in_disk_of_derivative_bound. Its actual slope error hb and center
residual hc are NOT supplied here; the physical N1 small-error step is OPEN.
In particular a Cauchy upper bound alone is not a small matching error. -/
theorem zero_disk_differentiability_input (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {M : ℝ} {n : ℕ} {a b r B σ : ℝ}
    (h : DiskControl p ell hell M n a b r B σ) :
    ∀ s ∈ closedBall (horizonDiskCenter n a b) r,
      DifferentiableAt ℂ (diskA p ell hell n a r B σ) s :=
  fun s hs => (h.2.1 s hs).differentiableAt

/-- Derivatives agree only on the INTERIOR of the true strict bank
overlap, where the pointwise identity holds on an actual neighborhood. -/
theorem disk_control_overlap_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {M : ℝ} {n : ℕ} {a b r B σ : ℝ} {s : ℂ}
    (h : DiskControl p ell hell M n a b r B σ)
    (hs : s ∈ ball (horizonDiskCenter n a b) r)
    (hd : 0 < (ExteriorJost.damping s σ).re) :
    deriv (diskA p ell hell n a r B σ) s = deriv (PhysicalIncidence.Ainc p ell hell σ) s := by
  have he : diskA p ell hell n a r B σ =ᶠ[𝓝 s] PhysicalIncidence.Ainc p ell hell σ := by
    filter_upwards [isOpen_ball.mem_nhds hs,
      (ExteriorJost.ray_damping_domain_open σ).mem_nhds hd] with t ht hdt
    exact h.2.2.2.2.2 t (ball_subset_closedBall ht) hdt.le
  exact he.deriv_eq

theorem actual_overlap_inner_derivative_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {M : ℝ} {n : ℕ} {a b r B σ : ℝ} {s : ℂ}
    (h : DiskControl p ell hell M n a b r B σ) (hr : 0 < r)
    (hs : s ∈ closedBall (horizonDiskCenter n a b) (r/2))
    (hd : 0 < (ExteriorJost.damping s σ).re) :
    ‖deriv (PhysicalIncidence.Ainc p ell hell σ) s‖ ≤ 2*M/r := by
  have hs' : s ∈ ball (horizonDiskCenter n a b) r :=
    mem_ball.mpr ((mem_closedBall.mp hs).trans_lt (by linarith))
  rw [←disk_control_overlap_derivative p ell hell h hs' hd]
  exact h.2.2.2.2.1 s hs

end RWZ.PhysicalIncidenceDisk

#print axioms RWZ.PhysicalIncidenceDisk.actual_disk_control
#print axioms RWZ.PhysicalIncidenceDisk.zero_disk_differentiability_input
