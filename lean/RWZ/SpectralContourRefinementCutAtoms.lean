import RWZ.SpectralContourRefinementRestored

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem clip_interval_right_bounds {a b c d : ℝ} (hab : a ≤ b)
    (hne : clip a b c < clip a b d) : c ≤ clip a b c ∧ clip a b d ≤ d := by
  have hc : c ≤ b := by
    by_contra hn
    have hb : b ≤ c := le_of_not_ge hn
    rw [clip_high hab hb] at hne
    exact (not_lt_of_ge (clip_bounds hab).2) hne
  have hd : a ≤ d := by
    by_contra hn
    have ha : d ≤ a := le_of_not_ge hn
    rw [clip_low hab ha] at hne
    exact (not_lt_of_ge (clip_bounds hab).1) hne
  constructor
  · exact le_min hc (le_max_right _ _)
  · simp only [clip,max_eq_right hd]
    exact min_le_right _ _

theorem actual_nonzero_atom_separation {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) {i j : ℕ} (hi : i < 5) (hj : j < n+1)
    (hn : fineAxisWeight P n j-axisWeight ell hell P i≠0)
    (hne : clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j) < clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1))) :
    0 < clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j) ∨
      clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1)) < 0 := by
  have hg := actual_common_partition_geometry P n
  have hab := (hg.1 i hi).1
  by_cases ha : axisWeight ell hell P i=0
  · have hb : fineAxisWeight P n j=1 := (mesh_weight_binary P.F P.ε 1 _ _ 0 j).resolve_left
      (by simpa [ha] using hn)
    have hr := clip_interval_right_bounds hab hne
    rcases fine_retained_axis_separation ell hell P n hj hb with hp|hm
    · exact Or.inl (hp.trans_le hr.1)
    · exact Or.inr (hr.2.trans_lt hm)
  · have hb : axisWeight ell hell P i=1 := (mesh_weight_binary P.F P.ε 1 _ _ 0 i).resolve_left ha
    rcases retained_axis_separation ell hell P hi hb with hp|hm
    · exact Or.inl (hp.trans_le (clip_bounds hab).1)
    · exact Or.inr ((clip_bounds hab).2.trans_lt hm)

noncomputable def actualCommonCutAtom {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) (i j : ℕ) : ℂ :=
  let u := clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j)
  let v := clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1))
  if v < 0 then ∫ ν in -v..-u,cutJump p ell hell T X Y ν else 0

theorem actual_axis_trace_positive (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (T X Y : ℝ)
    {y : ℝ} (hy : 0 < y) : axisTrace p ell hell T X Y y=0 := by
  have he := actual_integrand_upper_same p ell hell 1 (-1) T X Y
    (k:=point 1 0 y) (by simpa [point] using hy)
  simpa only [axisTrace,point,mul_zero,Complex.ofReal_zero,zero_add,sub_eq_zero] using he

theorem actual_axis_trace_negative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (T X Y : ℝ)
    {ν : ℝ} (hν : 0 < ν) : axisTrace p ell hell T X Y (-ν)=cutJump p ell hell T X Y ν := by
  have he (σ : ℝ) : point σ 0 (-ν)= -I*(ν:ℂ) := by simp [point];ring
  unfold axisTrace
  rw [he,he,actual_integrand_cut p ell hell (Or.inl rfl) T X Y hν,
    actual_integrand_cut p ell hell (Or.inr rfl) T X Y hν]
  unfold cutJump
  ring

/-- Physical NIA coordinates on each retained common atom, with positive
axis atoms zero and genuinely BOTH-bank differences on the negative axis. -/
theorem actual_common_atom_cut_dictionary {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ)
    {i j : ℕ} (hi : i < 5) (hj : j < n+1)
    (hn : fineAxisWeight P n j-axisWeight ell hell P i≠0) :
    actualCommonAtom P n p T X Y i j=actualCommonCutAtom P n p T X Y i j := by
  let u := clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j)
  let v := clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1))
  have huv : u ≤ v := clip_mono _ _ ((actual_common_partition_geometry P n).2 j hj).1
  change (∫ y in u..v,axisTrace p ell hell T X Y y)=
    (if v < 0 then ∫ ν in -v..-u,cutJump p ell hell T X Y ν else 0)
  by_cases he : u=v
  · rw [he,intervalIntegral.integral_same]
    split_ifs <;> simp
  · have hlt : u < v := lt_of_le_of_ne huv he
    rcases actual_nonzero_atom_separation P n hi hj hn hlt with hp|hm
    · have hv : ¬v < 0 := by linarith
      rw [if_neg hv]
      calc
        _ = ∫ _y in u..v,(0:ℂ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [Set.uIcc_of_le huv] at hy
          exact actual_axis_trace_positive p ell hell T X Y (hp.trans_le hy.1)
        _ = 0 := by simp
    · rw [if_pos hm]
      calc
        _ = ∫ ν in -v..-u,axisTrace p ell hell T X Y (-ν) := by
          simpa only [neg_neg] using intervalIntegral.integral_comp_neg
            (f:=fun ν : ℝ => axisTrace p ell hell T X Y (-ν)) (a:=u) (b:=v)
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro ν hν
          rw [Set.uIcc_of_le (neg_le_neg huv)] at hν
          exact actual_axis_trace_negative p ell hell T X Y ((neg_pos.mpr hm).trans_le hν.1)

/-- Actual literal NIA integrability for every nonzero negative atom. -/
theorem actual_common_cut_atom_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ)
    {i j : ℕ} (hi : i < 5) (hj : j < n+1)
    (hn : fineAxisWeight P n j-axisWeight ell hell P i≠0)
    (hv : clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1)) < 0) :
    IntervalIntegrable (cutJump p ell hell T X Y) volume
      (-clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1)))
      (-clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j)) := by
  have ht := actual_nonzero_common_atom_integrable P n p T X Y hi hj hn
  have hm := (IntervalIntegrable.iff_comp_neg.mp ht).symm
  apply hm.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with ν hν
  have hν' := Set.uIoc_subset_uIcc hν
  have hg := clip_mono (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1))
    ((actual_common_partition_geometry P n).2 j hj).1
  rw [Set.uIcc_of_le (neg_le_neg hg)] at hν'
  exact actual_axis_trace_negative p ell hell T X Y ((neg_pos.mpr hv).trans_le hν'.1)

end RWZ.SpectralContourRefinement
