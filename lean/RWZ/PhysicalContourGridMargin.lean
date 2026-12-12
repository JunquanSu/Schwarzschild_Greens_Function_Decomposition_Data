import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace RWZ.PhysicalContourGrid
open Set Complex

private theorem finite_positive_margin {ι : Type*} {S : Set ι} (hS : S.Finite)
    (f : ι→ℝ) {cap : ℝ} (hcap : 0<cap) (hpos : ∀ z∈S,0<f z) :
    ∃ δ : ℝ,0<δ ∧ δ<cap ∧ ∀ z∈S,δ≤f z := by
  classical
  revert hpos
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨cap/2,by positivity,by linarith,by simp⟩
  | @insert a S ha hS ih =>
    intro hpos
    have hfa := hpos a (mem_insert a S)
    obtain ⟨δ,hδ,hδcap,hδb⟩ := ih (fun z hz => hpos z (mem_insert_of_mem a hz))
    have hm : 0<min δ (f a) := lt_min hδ hfa
    refine ⟨min δ (f a)/2,by positivity,?_,?_⟩
    · linarith [min_le_left δ (f a)]
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl|hzS
      · linarith [min_le_right δ (f z)]
      · linarith [hδb z hzS,min_le_left δ (f a)]

/-- Minimal finite outer-box collar needed by the physical Cartesian mesh.
All margins are DERIVED; no uniform-margin conclusion is an input. -/
theorem finite_outer_box_margin {S : Set ℂ} (hS : S.Finite) {ε R c : ℝ}
    (hεR : ε<R) (hεc : ε<c)
    (hbox : ∀ z∈S,|z.re|<R ∧ -R<z.im ∧ z.im<c) :
    ∃ δ : ℝ,0<δ ∧ δ<min (R-ε) (c-ε) ∧ ∀ z∈S,
      |z.re|≤R-δ ∧ -R+δ≤z.im ∧ z.im≤c-δ := by
  let f : ℂ→ℝ := fun z => min (R-|z.re|) (min (z.im+R) (c-z.im))
  have hcap : 0<min (R-ε) (c-ε) := lt_min (by linarith) (by linarith)
  have hf : ∀ z∈S,0<f z := by
    intro z hz
    obtain ⟨hx,hy,hc⟩ := hbox z hz
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨δ,hδ,hδcap,hb⟩ := finite_positive_margin hS f hcap hf
  refine ⟨δ,hδ,hδcap,?_⟩
  intro z hz
  have hx := (hb z hz).trans (min_le_left (R-|z.re|) (min (z.im+R) (c-z.im)))
  have hy := (hb z hz).trans ((min_le_right (R-|z.re|) (min (z.im+R) (c-z.im))).trans
    (min_le_left (z.im+R) (c-z.im)))
  have hc := (hb z hz).trans ((min_le_right (R-|z.re|) (min (z.im+R) (c-z.im))).trans
    (min_le_right (z.im+R) (c-z.im)))
  exact ⟨by linarith,by linarith,by linarith⟩

end RWZ.PhysicalContourGrid
