import RWZ.ExteriorInverseHeightLimits

namespace RWZ
open Real Set Filter
open scoped Topology

theorem exterior_height_lower_bracket {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    ∃ b ∈ exteriorHeightInterval y, exteriorHeight y b < h := by
  have he : ∀ᶠ b in 𝓝[>] (max 0 (y-Real.pi)), exteriorHeight y b < h := by
    rcases lt_trichotomy y Real.pi with hπ|hπ|hπ
    · simpa only [max_eq_left (by linarith : y-Real.pi ≤ 0)] using
        (exterior_height_left_subcritical hy hπ).eventually_lt_atBot h
    · subst y
      simpa only [sub_self,max_self] using exterior_height_pi_left.eventually_lt_const hh
    · simpa only [max_eq_right (by linarith : 0 ≤ y-Real.pi)] using
        (exterior_height_left_supercritical hπ).eventually_lt_atBot h
  exact ((exterior_height_left_interval hy).and he).exists

theorem exterior_height_upper_bracket {h y : ℝ} (hy : 0 < y) :
    ∃ b ∈ exteriorHeightInterval y, h < exteriorHeight y b :=
  ((exterior_height_right_interval hy).and ((exterior_height_right hy).eventually_gt_atTop h)).exists

/-- Actual existence and uniqueness at every point of the upper right
halfplane, including its y=pi height. No inverse is an assumption. -/
theorem exterior_height_exists_unique {h y : ℝ} (hh : 0 < h) (hy : 0 < y) :
    ∃! b : ℝ, b ∈ exteriorHeightInterval y ∧ exteriorHeight y b = h := by
  obtain ⟨a,ha,hah⟩ := exterior_height_lower_bracket hh hy
  obtain ⟨c,hc,hch⟩ := exterior_height_upper_bracket (h := h) hy
  have hac : a < c := by
    by_contra he
    have hm := (exterior_height_strictMono y).monotoneOn hc ha (not_lt.mp he)
    linarith
  have hcont : ContinuousOn (exteriorHeight y) (Icc a c) := by
    intro b hb
    have hbi : b ∈ exteriorHeightInterval y :=
      ⟨lt_of_lt_of_le ha.1 hb.1,lt_of_le_of_lt hb.2 hc.2⟩
    exact (exterior_height_derivative y b hbi).continuousAt.continuousWithinAt
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hac.le hcont ⟨hah.le,hch.le⟩
  have hbi : b ∈ exteriorHeightInterval y :=
    ⟨lt_of_lt_of_le ha.1 hb.1,lt_of_le_of_lt hb.2 hc.2⟩
  refine ⟨b,⟨hbi,he⟩,?_⟩
  intro b' hb'
  exact (exterior_height_strictMono y).injOn hb'.1 hbi (hb'.2.trans he.symm)

noncomputable def exteriorHeightRoot (h y : ℝ) : ℝ :=
  if hi : 0 < h ∧ 0 < y then Classical.choose (ExistsUnique.exists (exterior_height_exists_unique hi.1 hi.2))
  else 0

theorem exterior_height_root (h y : ℝ) (hh : 0 < h) (hy : 0 < y) :
    exteriorHeightRoot h y ∈ exteriorHeightInterval y ∧ exteriorHeight y (exteriorHeightRoot h y) = h := by
  rw [exteriorHeightRoot,dif_pos ⟨hh,hy⟩]
  exact Classical.choose_spec (ExistsUnique.exists (exterior_height_exists_unique hh hy))

end RWZ
