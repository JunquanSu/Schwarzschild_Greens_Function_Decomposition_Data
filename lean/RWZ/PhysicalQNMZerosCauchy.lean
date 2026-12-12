import RWZ.PhysicalQNMZerosGeometry

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- Unit circles about every point of the root disk remain inside the SAME
fixed physical frequency disk. This is the clearance used for derivatives. -/
theorem root_unit_disk_contained (n : ℕ) {z : ℂ}
    (hz : z∈closedBall (center n) radius) :
    closedBall z 1⊆closedBall (-(realCenter n:ℂ)) (height+2) := by
  intro w hw
  have he : w+(realCenter n:ℂ)=(w-z)+(z-center n)-I*(height:ℂ) := by unfold PhysicalQNM.center; ring
  have hwz : ‖w-z‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hw
  have hzc : ‖z-center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hz
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,he]
  calc
    _ ≤ ‖w-z‖+‖z-center n‖+‖I*(height:ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 1+radius+height := by
      rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (lt_trans (by norm_num) height_clearance)]
      exact add_le_add_right (add_le_add hwz hzc) _
    _ ≤ height+2 := by linarith [radius_clearance]

/-- A whole-disk analytic error is differentiated by Cauchy's formula.
This is NOT differentiation of a pointwise big-O remainder. -/
theorem analytic_error_derivative (n : ℕ) (f : ℂ→ℂ) {ε : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (-(realCenter n:ℂ)) (height+2)))
    (hb : ∀w∈closedBall (-(realCenter n:ℂ)) (height+2), ‖f w-model w‖≤ε)
    {z : ℂ} (hz : z∈closedBall (center n) radius) :
    ‖deriv f z-deriv model z‖≤ε := by
  have hsub := root_unit_disk_contained n hz
  have hA : AnalyticOnNhd ℂ (fun w=>f w-model w)
      (closedBall (-(realCenter n:ℂ)) (height+2)) := by
    intro w hw
    have hm : AnalyticAt ℂ model w := by unfold model; fun_prop
    exact (hf w hw).sub hm
  have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (hA.differentiableOn.diffContOnCl_ball hsub)
    (fun w hw=>hb w (hsub (sphere_subset_closedBall hw)))
  rw [deriv_sub (hf z (center_disk_contained n z hz)).differentiableAt
    (model_hasDerivAt z).differentiableAt,div_one] at he
  exact he

theorem model_derivative_displacement (n : ℕ) {z : ℂ}
    (hz : z∈closedBall (center n) radius) :
    ‖deriv model z-4*(π:ℂ)*I‖≤32*π^2*‖z-center n‖ := by
  have hd : ‖z-center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have heq : ‖-4*(π:ℂ)*I*(z-center n)‖=4*π*‖z-center n‖ := by
    rw [norm_mul,norm_mul,norm_mul,norm_I,mul_one,norm_neg,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hn : ‖-4*(π:ℂ)*I*(z-center n)‖≤1 := by
    rw [heq]
    calc
      _ ≤ 4*π*radius := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (1/16:ℝ) := by unfold radius; field_simp; ring
      _ ≤ 1 := by norm_num
  rw [model_derivative_translate,
    show (4*(π:ℂ)*I)*Complex.exp (-4*(π:ℂ)*I*(z-center n))-4*(π:ℂ)*I=
      (4*(π:ℂ)*I)*(Complex.exp (-4*(π:ℂ)*I*(z-center n))-1) by ring,norm_mul]
  calc
    _ ≤ ‖4*(π:ℂ)*I‖*(2*‖-4*(π:ℂ)*I*(z-center n)‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hn) (norm_nonneg _)
    _ = _ := by rw [model_derivative_norm,heq]; ring

/-- Quantitative derivative at a displaced zero, with every derivative
error obtained from a holomorphic full disk. -/
theorem derivative_at_displaced_zero (n : ℕ) (f : ℂ→ℂ) {ε : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall (-(realCenter n:ℂ)) (height+2)))
    (hb : ∀w∈closedBall (-(realCenter n:ℂ)) (height+2), ‖f w-model w‖≤ε)
    {z : ℂ} (hz : z∈closedBall (center n) radius)
    (hd : ‖z-center n‖≤ε/(2*π)) :
    ‖deriv f z-4*(π:ℂ)*I‖≤(1+16*π)*ε := by
  calc
    _ ≤ ‖deriv f z-deriv model z‖+‖deriv model z-4*(π:ℂ)*I‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε+32*π^2*‖z-center n‖ :=
      add_le_add (analytic_error_derivative n f hf hb hz) (model_derivative_displacement n hz)
    _ ≤ ε+32*π^2*(ε/(2*π)) := add_le_add_left
      (mul_le_mul_of_nonneg_left hd (by positivity)) _
    _ = _ := by field_simp; ring

end RWZ.PhysicalQNMZeros
