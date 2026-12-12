import RWZ.SpectralContourCompletionRectangleGeometry

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric
open scoped Topology

theorem rectangle_frequency_norm (n : ℕ) {s : ℂ} (hs : RectangleFrequency n s) :
    goodRadius n≤‖s‖ := by
  rcases hs.2 with hi|hr
  · exact hi ▸ Complex.abs_im_le_norm s
  · have he : |s.re|=goodRadius n := by rw [hr,abs_neg,abs_of_pos (good_radius_positive n)]
    exact he ▸ Complex.abs_re_le_norm s

theorem rectangle_frequency_nonzero (n : ℕ) {s : ℂ} (hs : RectangleFrequency n s) : s≠0 :=
  norm_pos_iff.mp ((good_radius_positive n).trans_le (rectangle_frequency_norm n hs))

theorem rectangle_frequency_nonresonant (n : ℕ) {s : ℂ} (hs : RectangleFrequency n s) :
    HorizonNonresonant s ∧ HorizonNonresonant (-s) := by
  by_cases hi : s.im=0
  · have hr : s.re= -goodRadius n := by
      rcases hs.2 with he|he
      · rw [hi,abs_zero] at he
        exact False.elim ((good_radius_positive n).ne' he.symm)
      · exact he
    have he : s= -(goodRadius n:ℂ) := by apply Complex.ext <;> simp [hi,hr]
    have hn : ‖s‖=goodRadius n := by rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (good_radius_positive n)]
    exact horizon_arc_circle_nonresonant n s hn
  · have hall {z : ℂ} (hz : z.im≠0) : HorizonNonresonant z := by
      intro m _ he
      have him := congrArg Complex.im he
      simp [Complex.mul_im] at him
      exact hz (by linarith)
    exact ⟨hall hi,hall (by simpa using hi)⟩

theorem rectangle_frequency_gap (n : ℕ) {s : ℂ} (hs : RectangleFrequency n s)
    (hlarge : Real.log 2/(4*Real.pi)≤goodRadius n) :
    (1/2)*Real.exp (2*Real.pi*|s.im|)≤
      ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ := by
  have hside : |s.im|=goodRadius n ∨ -s.re=goodRadius n := by
    rcases hs.2 with hi|hr
    · exact Or.inl hi
    · exact Or.inr (by linarith)
  have hg := rectangle_monodromy_gap_right n hside hlarge
  rw [horizon_state_bounds_gap_dictionary]
  by_cases hi : s.im≤0
  · have he : ((|s.im|:ℝ):ℂ)-I*((-s.re:ℝ):ℂ)=I*s := by
      rw [abs_of_nonpos hi]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rwa [he] at hg
  · have he : ((|s.im|:ℝ):ℂ)-I*((-s.re:ℝ):ℂ)= -((starRingEnd ℂ) (I*s)) := by
      rw [abs_of_nonneg (le_of_not_ge hi)]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [he,horizon_state_bounds_difference_symmetry] at hg
    exact hg

theorem rectangle_frequency_gap_nonzero (n : ℕ) {s : ℂ} (hs : RectangleFrequency n s)
    (hlarge : Real.log 2/(4*Real.pi)≤goodRadius n) :
    horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)≠0 :=
  norm_pos_iff.mp ((mul_pos (by norm_num) (Real.exp_pos _)).trans_le (rectangle_frequency_gap n hs hlarge))

end RWZ.SpectralContourCompletion
