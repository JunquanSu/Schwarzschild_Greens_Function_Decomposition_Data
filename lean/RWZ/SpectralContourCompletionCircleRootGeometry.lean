import RWZ.SpectralContourCompletionQNMExhaustion

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

theorem selected_height_radius_small : height+radius<1/4 := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have he : height+radius=(16*Real.log 3+1)/(64*Real.pi) := by
    unfold height radius
    field_simp
    ring
  rw [he]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<64*Real.pi)).mpr
  nlinarith [Real.pi_gt_three]

/-- Exact selected-root circle cutoff, using only the TRUE fixed disks.
This also holds for low default disk positions as geometry; their actual
physical-pole certification is still supplied by the separate high cutoff. -/
theorem selected_good_circle_iff (ell : ℕ) (hell : 2≤ell) (m n : ℕ) :
    ‖kPole ell hell n‖<goodRadius m ↔ n<m := by
  have hnorm : ‖kPole ell hell n‖=‖sPole ell hell n‖ := by simp [kPole]
  have hd : ‖sPole ell hell n-PhysicalQNM.center n‖≤radius := by
    simpa only [mem_closedBall,dist_eq_norm] using selected_disk_geometry ell hell n
  have hu : ‖sPole ell hell n‖≤radius+realCenter n+height := by
    have hh := norm_add_le (sPole ell hell n-PhysicalQNM.center n) (PhysicalQNM.center n)
    rw [sub_add_cancel] at hh
    linarith [QNMExhaustion.center_norm_bound n]
  have hr := (abs_le.mp (selected_coordinate_bounds ell hell n).1).2
  rw [hnorm]
  constructor
  · intro hsmall
    by_contra hnm
    have hcast : (m:ℝ)≤(n:ℝ) := by exact_mod_cast le_of_not_gt hnm
    have hlow : -(sPole ell hell n).re≤‖sPole ell hell n‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    unfold realCenter at hr
    unfold goodRadius at hsmall
    linarith [radius_clearance]
  · intro hnm
    have hcast : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m from hnm)
    unfold realCenter at hu
    unfold goodRadius
    linarith [selected_height_radius_small]

theorem selected_conjugate_good_circle_iff (ell : ℕ) (hell : 2≤ell) (m n : ℕ) :
    ‖I*conj (sPole ell hell n)‖<goodRadius m ↔ n<m := by
  simpa only [kPole,norm_mul,norm_I,one_mul,Complex.norm_conj] using selected_good_circle_iff ell hell m n

end RWZ.SpectralContourCompletion
