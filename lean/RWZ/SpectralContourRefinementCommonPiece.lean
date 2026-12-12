import RWZ.SpectralContourRefinementPolePeriod

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def clip (a b t : ℝ) : ℝ := min b (max a t)

noncomputable def commonPiece (f : ℝ→ℂ) (a b c d : ℝ) : ℂ :=
  ∫ t in clip a b c..clip a b d,f t

theorem clip_bounds {a b t : ℝ} (hab : a ≤ b) : a ≤ clip a b t ∧ clip a b t ≤ b := by
  exact ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩

theorem clip_mono (a b : ℝ) : Monotone (clip a b) := by
  intro x y hxy
  exact min_le_min_left b (max_le_max_left a hxy)

theorem clip_low {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) : clip a b t=a := by
  simp [clip,max_eq_left ht,min_eq_right hab]

theorem clip_high {a b t : ℝ} (_hab : a ≤ b) (ht : b ≤ t) : clip a b t=b := by
  simp [clip,min_eq_left (ht.trans (le_max_right _ _))]

theorem common_piece_integrable {f : ℝ→ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable f volume (clip a b c) (clip a b d) := by
  apply hf.mono_set
  rw [Set.uIcc_of_le hab,Set.uIcc_of_le (clip_mono a b hcd)]
  exact Set.Icc_subset_Icc (clip_bounds hab).1 (clip_bounds hab).2

theorem common_piece_integrable_right {f : ℝ→ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : IntervalIntegrable f volume c d) :
    IntervalIntegrable f volume (clip a b c) (clip a b d) := by
  by_cases hbc : b ≤ c
  · rw [clip_high hab hbc,clip_high hab (hbc.trans hcd)]
  · by_cases hda : d ≤ a
    · rw [clip_low hab (hcd.trans hda),clip_low hab hda]
    · have hc : c ≤ b := le_of_not_ge hbc
      have ha : a ≤ d := le_of_not_ge hda
      have e1 : clip a b c=max a c := min_eq_right (max_le hab hc)
      have e2 : clip a b d=min b d := by simp [clip,max_eq_right ha]
      apply hf.mono_set
      rw [Set.uIcc_of_le hcd,Set.uIcc_of_le (clip_mono a b hcd)]
      apply Set.Icc_subset_Icc
      · rw [e1];exact le_max_right _ _
      · rw [e2];exact min_le_right _ _

/-- A common atom is the SAME oriented interval whichever original row
is split. Disjoint rows yield a degenerate zero interval. -/
theorem common_piece_symm (f : ℝ→ℂ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    commonPiece f a b c d=commonPiece f c d a b := by
  by_cases hbc : b ≤ c
  · simp only [commonPiece,clip_high hab (hbc.trans hcd),clip_high hab hbc,
      clip_low hcd (hab.trans hbc),clip_low hcd hbc,intervalIntegral.integral_same]
  · by_cases hda : d ≤ a
    · simp only [commonPiece,clip_low hab (hcd.trans hda),clip_low hab hda,
        clip_high hcd hda,clip_high hcd (hda.trans hab),intervalIntegral.integral_same]
    · have hc : c ≤ b := le_of_not_ge hbc
      have ha : a ≤ d := le_of_not_ge hda
      have e1 : clip a b c=max a c := min_eq_right (max_le hab hc)
      have e2 : clip a b d=min b d := by simp [clip,max_eq_right ha]
      have e3 : clip c d a=max c a := min_eq_right (max_le hcd ha)
      have e4 : clip c d b=min d b := by simp [clip,max_eq_right hc]
      simp [commonPiece,e1,e2,e3,e4,max_comm,min_comm]

/-- Exact finite partition of one genuine L1 row by ALL endpoints of a
second grid; no nesting or positivity of changed weights is assumed. -/
theorem common_piece_split {f : ℝ→ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (g : ℕ→ℝ) (n : ℕ)
    (hg : ∀ j < n,g j ≤ g (j+1)) (hlo : g 0 ≤ a) (hhi : b ≤ g n) :
    (∑ j∈range n,commonPiece f a b (g j) (g (j+1)))=∫ t in a..b,f t := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun j => clip a b (g j)) (n:=n)
    (fun j hj => common_piece_integrable hab (hg j hj) hf)
  simpa only [commonPiece,clip_low hab hlo,clip_high hab hhi] using h

end RWZ.SpectralContourRefinement
