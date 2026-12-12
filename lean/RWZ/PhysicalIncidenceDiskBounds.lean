import RWZ.PhysicalIncidenceDisk

namespace RWZ.PhysicalIncidenceDisk
open Set Filter Metric GreenKernel
open scoped Topology

theorem pairing_bound {H G q1 q2 : ℂ} {C D : ℝ} (hC : 0 ≤ C)
    (hH : ‖H‖ ≤ C) (hG : ‖G‖ ≤ C) (hq1 : ‖q1‖ ≤ D) (hq2 : ‖q2‖ ≤ D) :
    ‖(H*q2+G*q1)/2‖ ≤ C*D := by
  calc
    _ = ‖H*q2+G*q1‖/2 := by rw [norm_div]; norm_num
    _ ≤ (‖H‖*‖q2‖+‖G‖*‖q1‖)/2 := div_le_div_of_nonneg_right
      (by simpa only [norm_mul] using norm_add_le (H*q2) (G*q1)) (by norm_num)
    _ ≤ (C*D+C*D)/2 := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul hH hq2 (norm_nonneg _) hC)
        (mul_le_mul hG hq1 (norm_nonneg _) hC)) (by norm_num)
    _ = _ := by ring

/-- Actual physical whole-disk upper bound. C_H, C_U and the cutoff are
OUTPUTS of the frozen physical row theorems; no desired state bound,
small matching error or inverse-incidence bound is a premise. -/
theorem actual_uniform_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a r B : ℝ) (hr : 0 ≤ r) (hB : 0 ≤ B)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) :
    ∃ M : ℝ, 0 < M ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      8*(width B r+1) ≤ scale n a ∧
      ∀ b : ℝ, |b| ≤ B → ∀ σ : ℝ, (σ=1 ∨ σ=-1) →
      ∀ s : ℂ, s ∈ closedBall (horizonDiskCenter n a b) r →
        ‖diskA p ell hell n a r B σ s‖ ≤ M := by
  obtain ⟨CH,hCH,NH,hH⟩ := horizon_disk_bounds_disk_rows p ell hell a r B hr hB ha ha'
  obtain ⟨CU,hCU,hU⟩ := ExteriorCollar.collar_family_uniform_bound p ell hell
    (width_positive hB hr) height_valid
  obtain ⟨NR,hRcut⟩ := collar_cutoff (B:=B) (r:=r) (cell_control hr ha ha').1
  let M := CH*Real.exp 2*CU
  refine ⟨M,by dsimp [M]; positivity,max NH NR,?_⟩
  intro n hn
  have hnH : NH ≤ n := (le_max_left NH NR).trans hn
  have hnR : NR ≤ n := (le_max_right NH NR).trans hn
  have hR := hRcut n hnR
  refine ⟨hR,?_⟩
  intro b hb σ hσ s hs
  have hh := (hH n hnH b hb (1/scale n a)).2.2 s hs
  have he : CH*Real.exp (((n:ℝ)/2+a+r)*|1/scale n a|) ≤ CH*Real.exp 2 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (fixed_anchor_exponent hr hB ha ha' hR)) hCH.le
  have hq := hU (scale n a) σ s hR hσ (disk_subset_collar hb hs)
  have hq1 := (norm_fst_le (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s)).trans hq
  have hq2 := (norm_snd_le (ExteriorCollar.collarFamily p ell (width B r) (scale n a) height σ s)).trans hq
  exact pairing_bound (mul_pos hCH (Real.exp_pos 2)).le
    (hh.1.trans he) (hh.2.trans he) hq1 hq2

end RWZ.PhysicalIncidenceDisk

#print axioms RWZ.PhysicalIncidenceDisk.actual_uniform_bound
