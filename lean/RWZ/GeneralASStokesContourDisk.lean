import RWZ.GeneralASStokesContourParameters

namespace RWZ
open Set Filter Metric
open scoped Topology

/-- The actual AS center has a whole fixed local disk of strict damping,
for every physical integer multipole. No high-frequency collar cutoff. -/
theorem gasc_disk_damping (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈closedBall (waeAS ell) (1/8:ℝ)) :
    1/4≤(ExteriorCollar.damping s bankDerivativeTilt σ).re := by
  have hn : ‖s+(gascGamma ell:ℂ)‖≤(1/8:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,waeAS,sub_neg_eq_add] using hs
  have hr := (Complex.abs_re_le_norm _).trans hn
  have hi := (Complex.abs_im_le_norm _).trans hn
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hr hi
  have hg := gasc_gamma_ge_four ell hell
  rcases hσ with rfl|rfl <;>
    norm_num [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re,Complex.mul_im] <;>
    linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem gasc_disk_subset (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    closedBall (waeAS ell) (1/8:ℝ)⊆ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  intro s hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (gasc_disk_damping ell hell hσ hs)

theorem gasc_disk_frequency (ell : ℕ) (hell : 2≤ell) {s : ℂ}
    (hs : s∈closedBall (waeAS ell) (1/8:ℝ)) :
    3≤‖s‖ ∧ ‖s‖≤gascGamma ell+1 ∧ s≠0 := by
  have hn : ‖s+(gascGamma ell:ℂ)‖≤(1/8:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,waeAS,sub_neg_eq_add] using hs
  have hg := gasc_gamma_ge_four ell hell
  have hnorm : ‖(gascGamma ell:ℂ)‖=gascGamma ell := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gasc_gamma_positive ell hell)]
  have hu := norm_sub_le (s+(gascGamma ell:ℂ)) (gascGamma ell:ℂ)
  have hl := norm_sub_le (s+(gascGamma ell:ℂ)) s
  rw [add_sub_cancel_right,hnorm] at hu
  rw [add_sub_cancel_left,hnorm] at hl
  refine ⟨by linarith,by linarith,?_⟩
  intro he
  subst s
  rw [zero_add,hnorm] at hn
  linarith

theorem gasc_as_damping (ell:ℕ) (σ:ℝ) :
    (ExteriorCollar.damping (waeAS ell) bankDerivativeTilt σ).re=gascGamma ell/8 := by
  simp [waeAS,ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]
  ring

end RWZ
