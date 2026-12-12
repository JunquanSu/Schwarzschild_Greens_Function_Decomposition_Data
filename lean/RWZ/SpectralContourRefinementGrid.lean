import RWZ.ActualFiniteSpectralContour

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset
open scoped Topology BigOperators

noncomputable def affineGrid (a b : ℝ) (n i : ℕ) : ℝ :=
  a+(i:ℝ)*(b-a)/(n+1)

theorem affine_grid_zero (a b : ℝ) (n : ℕ) : affineGrid a b n 0=a := by
  simp [affineGrid]

theorem affine_grid_end (a b : ℝ) (n : ℕ) : affineGrid a b n (n+1)=b := by
  have hn : (n:ℝ)+1≠0 := by positivity
  simp only [affineGrid,Nat.cast_add,Nat.cast_one]
  rw [mul_div_cancel_left₀ (b-a) hn]
  ring

theorem affine_grid_step (a b : ℝ) (n i : ℕ) :
    affineGrid a b n (i+1)-affineGrid a b n i=(b-a)/(n+1) := by
  simp only [affineGrid,Nat.cast_add,Nat.cast_one]
  ring

theorem affine_grid_mono (a b : ℝ) (hab : a≤b) (n : ℕ) : Monotone (affineGrid a b n) := by
  intro i j hij
  unfold affineGrid
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (sub_nonneg.mpr hab)) (by positivity)) a

theorem affine_grid_bounds (a b : ℝ) (hab : a≤b) (n : ℕ) {i : ℕ} (hi : i<n+1) :
    a≤affineGrid a b n i ∧ affineGrid a b n i≤affineGrid a b n (i+1) ∧
      affineGrid a b n (i+1)≤b := by
  have hm := affine_grid_mono a b hab n
  refine ⟨?_,hm (Nat.le_succ i),?_⟩
  · have hz := hm (Nat.zero_le i)
    rw [affine_grid_zero] at hz
    exact hz
  · have he := hm (show i+1≤n+1 by omega)
    rw [affine_grid_end] at he
    exact he

/-- Actual finite truncation produces BOTH arbitrarily small physical
coordinate increments; no fitted grid size or desired clearance input. -/
theorem fine_count_exists (R c h : ℝ) (hh : 0<h) :
    ∃ n : ℕ, R/(n+1)<h ∧ (R+c)/(n+1)<h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (R/h) ((R+c)/h))
  have hp : (n:ℝ)+1>0 := by positivity
  have h1 : R/h<(n:ℝ)+1 := (le_max_left _ _).trans_lt (hn.trans (by linarith))
  have h2 : (R+c)/h<(n:ℝ)+1 := (le_max_right _ _).trans_lt (hn.trans (by linarith))
  refine ⟨n,(div_lt_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩
  · simpa only [mul_comm] using (div_lt_iff₀ hh).mp h1
  · simpa only [mul_comm] using (div_lt_iff₀ hh).mp h2

end RWZ.SpectralContourRefinement
