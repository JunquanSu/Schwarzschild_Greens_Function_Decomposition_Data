import RWZ.PhysicalQNMConstruction
import RWZ.PhysicalQNMZerosNormalizer
import RWZ.PhysicalQNMZerosSimple

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- The actual family, with fixed real geometry while frequency varies. -/
noncomputable def centeredFamily (ell : ℕ) (hell : 2≤ell) (n : ℕ) : ℂ → ℂ :=
  family ell hell (height+2) (realCenter n)

theorem width_pos : 0<height+2 := by linarith [height_clearance]

theorem realCenter_pos (n : ℕ) : 0<realCenter n := by
  unfold realCenter
  positivity

theorem center_disk_interior (n : ℕ) {s : ℂ}
    (hs : s∈closedBall (center n) radius) :
    s∈ball (-(realCenter n:ℂ)) (height+2) := by
  have he : s+(realCenter n:ℂ)=(s-center n)-I*(height:ℂ) := by unfold PhysicalQNM.center; ring
  have hd : ‖s-center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add,he]
  calc
    _ ≤ ‖s-center n‖+‖I*(height:ℂ)‖ := norm_sub_le _ _
    _ ≤ radius+height := by
      rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (lt_trans (by norm_num) height_clearance)]
      exact add_le_add_right hd _
    _ < _ := by linarith [radius_clearance]

theorem center_disk_factor_bound (n : ℕ) {s : ℂ}
    (hs : s∈closedBall (center n) radius) :
    (1/3:ℝ)≤‖PhysicalIncidenceProjector.factor s‖ :=
  factor_clearance_near_center (center_exp n)
    ((show ‖s-center n‖≤radius by simpa only [mem_closedBall,dist_eq_norm] using hs).trans
      radius_clearance.le)

theorem centeredFamily_analytic (ell : ℕ) (hell : 2≤ell) (n : ℕ)
    (hR : PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n) :
    AnalyticOnNhd ℂ (centeredFamily ell hell n)
      (closedBall (-(realCenter n:ℂ)) (height+2)) :=
  family_analytic ell hell width_pos hR

/-- The genuine physical dictionaries include simplicity in both ordinary
incidence and the source-normalized Wronskian, not just the regularized zero. -/
theorem centered_simple_zero (ell : ℕ) (hell : 2≤ell) (n : ℕ)
    (hR : PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n)
    {s : ℂ} (hs : s∈closedBall (center n) radius)
    (hz : centeredFamily ell hell n s=0)
    (hd : deriv (centeredFamily ell hell n) s≠0) :
    PhysicalIncidence.Ainc .axial ell hell 1 s=0 ∧
      deriv (PhysicalIncidence.Ainc .axial ell hell 1) s≠0 ∧
      ContinuedUP.fullW .axial ell hell 1 s=0 ∧
      deriv (ContinuedUP.fullW .axial ell hell 1) s≠0 ∧
      deriv (centeredFamily ell hell n) s=PhysicalIncidenceProjector.factor s*
        deriv (PhysicalIncidence.Ainc .axial ell hell 1) s ∧
      deriv (ContinuedUP.fullW .axial ell hell 1) s=(-2*s)*
        deriv (PhysicalIncidence.Ainc .axial ell hell 1) s := by
  have hb := center_disk_plus_bank n s hs
  exact simple_zero_transfer ell hell width_pos hR (center_disk_interior n hs)
    hb.2.2.1 (regularizer_nonzero s hb.1) hz hd

end RWZ.PhysicalQNMZeros
