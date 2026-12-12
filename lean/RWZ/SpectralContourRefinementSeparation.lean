import RWZ.SpectralContourRefinementPlan

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

private theorem finite_positive_bound {α : Type*} (S : Finset α) (f : α→ℝ)
    (hp : ∀ z∈S,0<f z) : ∃ d : ℝ,0<d ∧ ∀ z∈S,d≤f z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨d,hd,hb⟩ := ih (fun z hz => hp z (mem_insert_of_mem hz))
    have hfa := hp a (mem_insert_self a S)
    refine ⟨min d (f a),lt_min hd hfa,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hb z hz)

theorem box_distance_symm (z w : ℂ) : boxDistance z w=boxDistance w z := by
  simp only [boxDistance,abs_sub_comm]

theorem box_distance_triangle (x y z : ℂ) : boxDistance x z≤boxDistance x y+boxDistance y z := by
  apply max_le
  · exact (abs_sub_le x.re y.re z.re).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le x.im y.im z.im).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem box_radius_compare (x y : ℂ) : boxRadius x≤boxDistance x y+boxRadius y := by
  apply max_le
  · calc
      |x.re| = |(x.re-y.re)+y.re| := by congr 1;ring
      _ ≤ |x.re-y.re|+|y.re| := abs_add _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      |x.im| = |(x.im-y.im)+y.im| := by congr 1;ring
      _ ≤ |x.im-y.im|+|y.im| := abs_add _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Automatic common positive separation scale for the ACTUAL finite
possible-pole set, origin square, and nonaxis points. Repeated physical
bank labels do not duplicate a geometric point in this Finset. -/
theorem actual_separation_scale {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (hg : P.ε∉PhysicalContourRadii.badLevels ell hell)
    {η : ℝ} (hη : 0<η) : ∃ h : ℝ,0<h ∧ h<η ∧
      (∀ k∈P.F,P.ε+16*h≤boxRadius k) ∧
      (∀ k∈P.F,∀ l∈P.F,k≠l→16*h≤boxDistance k l) ∧
      (∀ k∈P.F,k.re≠0→16*h≤|k.re|) := by
  classical
  obtain ⟨d0,hd0,h0⟩ := finite_positive_bound P.F (fun k => boxRadius k-P.ε)
    (fun k hk => sub_pos.mpr (actual_finite_origin_gap P hg hk))
  let S := P.F.offDiag
  obtain ⟨d1,hd1,h1⟩ := finite_positive_bound S (fun q : ℂ × ℂ => boxDistance q.1 q.2) (by
    intro q hq
    exact box_distance_pos (Finset.mem_offDiag.mp hq).2.2)
  let A := P.F.filter (fun k => k.re≠0)
  obtain ⟨d2,hd2,h2⟩ := finite_positive_bound A (fun k => |k.re|) (by
    intro k hk
    exact abs_pos.mpr (Finset.mem_filter.mp hk).2)
  let h := min η (min d0 (min d1 d2))/32
  have hm : 0<min η (min d0 (min d1 d2)) := lt_min hη (lt_min hd0 (lt_min hd1 hd2))
  have hh : 0<h := div_pos hm (by norm_num)
  have hhη : h<η := by dsimp [h]; nlinarith [min_le_left η (min d0 (min d1 d2))]
  have ha : 16*h≤d0 := by dsimp [h]; nlinarith [(min_le_right η (min d0 (min d1 d2))).trans (min_le_left d0 (min d1 d2))]
  have hb : 16*h≤d1 := by dsimp [h]; nlinarith [(min_le_right η (min d0 (min d1 d2))).trans ((min_le_right d0 (min d1 d2)).trans (min_le_left d1 d2))]
  have hc : 16*h≤d2 := by dsimp [h]; nlinarith [(min_le_right η (min d0 (min d1 d2))).trans ((min_le_right d0 (min d1 d2)).trans (min_le_right d1 d2))]
  refine ⟨h,hh,hhη,?_,?_,?_⟩
  · intro k hk
    have hs := ha.trans (h0 k hk)
    linarith
  · intro k hk l hl hne
    exact hb.trans (h1 (k,l) (Finset.mem_offDiag.mpr ⟨hk,hl,hne⟩))
  · intro k hk hne
    exact hc.trans (h2 k (Finset.mem_filter.mpr ⟨hk,hne⟩))

def poleWindow (k : ℂ) (h : ℝ) : Set ℂ := {z | boxDistance z k<2*h}

/-- The actual local pole windows are mutually disjoint and disjoint
from the slightly enlarged origin hole. They do NOT have zero integral. -/
theorem actual_windows_disjoint {ell : ℕ} {hell : 2≤ell} {c h : ℝ}
    (P : ContourPlan ell hell c) (hh : 0<h)
    (ho : ∀ k∈P.F,P.ε+16*h≤boxRadius k)
    (hp : ∀ k∈P.F,∀ l∈P.F,k≠l→16*h≤boxDistance k l) :
    (∀ k∈P.F,Disjoint (poleWindow k h) (originBox (P.ε+2*h))) ∧
    (∀ k∈P.F,∀ l∈P.F,k≠l→Disjoint (poleWindow k h) (poleWindow l h)) := by
  constructor
  · intro k hk
    apply Set.disjoint_left.mpr
    intro z hz hoz
    have hrad : boxRadius z<P.ε+2*h := max_lt hoz.1 hoz.2
    have hdist : boxDistance k z<2*h := by rw [box_distance_symm];exact hz
    have htri := box_radius_compare k z
    have hl := ho k hk
    linarith
  · intro k hk l hl hne
    apply Set.disjoint_left.mpr
    intro z hz hzl
    have hdist : boxDistance k z<2*h := by rw [box_distance_symm];exact hz
    have htri := box_distance_triangle k z l
    have hb := hp k hk l hl hne
    change boxDistance z l<2*h at hzl
    linarith

end RWZ.SpectralContourRefinement
