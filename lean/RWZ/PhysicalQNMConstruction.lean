import RWZ.PhysicalQNMGeometry

namespace RWZ.PhysicalQNM
open Real Complex Set Filter Metric
open scoped Topology

/-- Internal proof instrument only. The actual physical consumer must
discharge its entire-circle error from the admitted actual N1 theorem. -/
theorem model_perturbation_zero (n : ℕ) (f : ℂ → ℂ) (ε : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall (-(realCenter n:ℂ)) (height+2)))
    (hε : ε ≤ 1/32)
    (hb : ∀ z ∈ closedBall (-(realCenter n:ℂ)) (height+2), ‖f z-model z‖ ≤ ε) :
    ∃ z ∈ closedBall (center n) radius, f z = 0 ∧ deriv f z ≠ 0 ∧
      ‖z-center n‖ ≤ ε/(2*π) ∧ ∀ w ∈ closedBall (center n) radius, f w = 0 → w = z := by
  have hslope : (4*(π:ℂ)*I) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hc : ‖f (center n)‖ ≤ ε := by
    have hh := hb (center n) (center_disk_contained n (center n) (mem_closedBall_self radius_pos.le))
    simpa only [model_center,sub_zero] using hh
  have hcenter : ‖f (center n)‖ ≤ radius*‖4*(π:ℂ)*I‖/2 := by
    have he : radius*‖4*(π:ℂ)*I‖/2 = (1/32:ℝ) := by
      rw [model_derivative_norm]
      unfold radius
      field_simp
      ring
    rw [he]
    exact hc.trans hε
  have hder (z : ℂ) (hz : z ∈ closedBall (center n) radius) :
      ‖deriv f z-deriv model z‖ ≤ ε := by
    have hsub : closedBall z 1 ⊆ closedBall (-(realCenter n:ℂ)) (height+2) := by
      intro w hw
      have he : w+(realCenter n:ℂ) = (w-z)+(z-center n)-I*(height:ℂ) := by unfold center; ring
      have hwz : ‖w-z‖ ≤ 1 := by simpa only [mem_closedBall,dist_eq_norm] using hw
      have hzc : ‖z-center n‖ ≤ radius := by simpa only [mem_closedBall,dist_eq_norm] using hz
      rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add,he]
      calc
        _ ≤ ‖w-z‖+‖z-center n‖+‖I*(height:ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ 1+radius+height := by
          rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (lt_trans (by norm_num) height_clearance)]
          exact add_le_add_right (add_le_add hwz hzc) _
        _ ≤ height+2 := by linarith [radius_clearance]
    have hA : AnalyticOnNhd ℂ (fun w => f w-model w)
        (closedBall (-(realCenter n:ℂ)) (height+2)) := by
      intro w hw
      have hm : AnalyticAt ℂ model w := by unfold model; fun_prop
      exact (hf w hw).sub hm
    have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
      (hA.differentiableOn.diffContOnCl_ball hsub)
      (fun w hw => hb w (hsub (sphere_subset_closedBall hw)))
    rw [deriv_sub ((hf z (center_disk_contained n z hz)).differentiableAt)
      (model_hasDerivAt z).differentiableAt,div_one] at he
    exact he
  have hdiff (z : ℂ) (hz : z ∈ closedBall (center n) radius) : DifferentiableAt ℂ f z :=
    (hf z (center_disk_contained n z hz)).differentiableAt
  have hbound (z : ℂ) (hz : z ∈ closedBall (center n) radius) :
      ‖deriv f z-4*(π:ℂ)*I‖ ≤ ‖4*(π:ℂ)*I‖/2 := by
    calc
      _ ≤ ‖deriv f z-deriv model z‖+‖deriv model z-4*(π:ℂ)*I‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε+‖4*(π:ℂ)*I‖/8 := add_le_add (hder z hz) (model_derivative_disk n z hz)
      _ ≤ _ := by rw [model_derivative_norm]; nlinarith [Real.pi_gt_three]
  obtain ⟨z,hz,hfz,hsimple,hd,hunique⟩ := zero_in_disk_of_derivative_bound radius_pos hslope hdiff hbound hcenter
  refine ⟨z,hz,hfz,hsimple,hd.trans ?_,hunique⟩
  rw [model_derivative_norm]
  calc
    _ ≤ 2*ε/(4*π) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
    _ = _ := by ring

end RWZ.PhysicalQNM
