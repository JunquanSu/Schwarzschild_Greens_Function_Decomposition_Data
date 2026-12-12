import RWZ.ZeroDisk

namespace RWZ
open Set Metric

/-- The root is recovered from the general construction, not supplied as
a zero premise to it. The defining affine function is a known-answer input. -/
theorem zero_disk_affine_control (a β : ℂ) (r : ℝ) (hr : 0 < r)
    (ha : a ≠ 0) (hβ : ‖β‖ ≤ r/2) :
    β ∈ closedBall (0:ℂ) r ∧
      deriv (fun z : ℂ => a*(z-β)) β ≠ 0 ∧
      ∀ z ∈ closedBall (0:ℂ) r, a*(z-β) = 0 → z = β := by
  let f := fun z : ℂ => a*(z-β)
  have hd (z : ℂ) : HasDerivAt f a z := by
    simpa only [f,id_eq,mul_one] using ((hasDerivAt_id z).sub_const β).const_mul a
  have hb (z : ℂ) (_ : z ∈ closedBall (0:ℂ) r) : ‖deriv f z-a‖ ≤ ‖a‖/2 := by
    rw [(hd z).deriv,sub_self,norm_zero]
    positivity
  have hc : ‖f 0‖ ≤ r*‖a‖/2 := by
    dsimp [f]
    simp only [zero_sub,norm_mul,norm_neg]
    calc
      _ ≤ ‖a‖*(r/2) := mul_le_mul_of_nonneg_left hβ (norm_nonneg a)
      _ = _ := by ring
  obtain ⟨z,hz,hfz,hsimple,_hdist,hunique⟩ := zero_in_disk_of_derivative_bound hr ha
    (fun z _ => (hd z).differentiableAt) hb hc
  have he : z = β := sub_eq_zero.mp ((mul_eq_zero.mp hfz).resolve_left ha)
  subst z
  exact ⟨hz,hsimple,hunique⟩

theorem zero_disk_constant_wrong_margin_rejected :
    ¬ ‖deriv (fun _ : ℂ => (0:ℂ)) 0-(1:ℂ)‖ ≤ ‖(1:ℂ)‖/2 := by
  norm_num

theorem zero_disk_zero_slope_rejected : ¬ (0:ℂ) ≠ 0 := by simp

example : (1/4:ℂ) ∈ closedBall (0:ℂ) 1 := by
  exact (zero_disk_affine_control 2 (1/4) 1 (by norm_num) (by norm_num)
    (by norm_num [norm_div])).1

end RWZ
