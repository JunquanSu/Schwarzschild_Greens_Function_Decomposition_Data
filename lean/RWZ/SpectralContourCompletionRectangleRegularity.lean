import RWZ.SpectralContourCompletionRectangleKernel
import RWZ.ActualFiniteSpectralContour

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ExteriorJost ActualFiniteSpectralContour FrequencyContourMeromorphic
open scoped Topology

theorem rectangle_lattice_factor_nonzero (n : ℕ) : latticeFactor (-(goodRadius n:ℂ))≠0 := by
  have hs : Real.sin (2*Real.pi*goodRadius n)≠0 := by
    intro he
    have hphase := (good_radius_phase n).1
    rw [show 4*Real.pi*goodRadius n=2*(2*Real.pi*goodRadius n) by ring,Real.sin_two_mul,he] at hphase
    norm_num at hphase
  rw [lattice_factor_cut]
  apply Complex.ofReal_ne_zero.mpr
  simpa only [mul_neg,Real.sin_neg,neg_ne_zero] using hs

/-- Actual regularity on the rectangular boundary, including both
distinct cut-bank endpoints. Source W and lattice clearance are derived. -/
theorem rectangle_actual_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,1≤A ∧ ∀ (n : ℕ) (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → (|k.re|=goodRadius n ∨ k.im= -goodRadius n) →
      A≤goodRadius n → ∀ T X Y : ℝ,AnalyticAt ℂ (integrand p ell hell σ T X Y) k := by
  obtain ⟨C,A,_,hA,hbound⟩ := rectangle_full_green_bound p ell hell
  refine ⟨A,hA,?_⟩
  intro n σ k hσ hi hr hside hlarge T X Y
  have hW := (hbound n σ k hσ hi hr hside hlarge 0 0).1
  apply actual_integrand_analytic p ell hell hσ T X Y
  by_cases hpos : 0<σ*k.re
  · exact Or.inr (Or.inl ⟨hpos,hW⟩)
  · have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hkre : k.re=0 := (mul_eq_zero.mp (le_antisymm (le_of_not_gt hpos) hr)).resolve_left hσ0
    have hkim : k.im= -goodRadius n := by
      rcases hside with hx|hy
      · rw [hkre,abs_zero] at hx
        exact False.elim ((good_radius_positive n).ne' hx.symm)
      · exact hy
    have hcoord : -I*k= -(goodRadius n:ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hkre,hkim]
    have hnot : goodRadius n∉possibleCutPoles p ell hell σ := by
      intro hp
      rcases hp.2 with hl|hw
      · exact rectangle_lattice_factor_nonzero n hl
      · exact hW (hcoord ▸ hw)
    exact Or.inr (Or.inr ⟨hkre,by rw [hkim];exact neg_neg_of_pos (good_radius_positive n),by simpa [hkim] using hnot⟩)

/-- Correct closed lower-bank dictionary, not a relabelled opposite
bank. At Re(k)=0 the actual cut-germ overlap supplies the boundary value. -/
theorem rectangle_actual_integrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ}
    (_hi : k.im≤0) (hr : 0≤σ*k.re) (hside : |k.re|=goodRadius n ∨ k.im= -goodRadius n)
    (T X Y : ℝ) : integrand p ell hell σ T X Y k=
      Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ (-I*k) X Y := by
  unfold integrand
  congr 1
  by_cases hp : 0<σ*k.re
  · exact bank_kernel_ordinary p ell hell hσ ((physical_bank_dictionary σ k).mpr hp) X Y
  · have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hkre : k.re=0 := (mul_eq_zero.mp (le_antisymm (le_of_not_gt hp) hr)).resolve_left hσ0
    have hkim : k.im= -goodRadius n := by
      rcases hside with hx|hy
      · rw [hkre,abs_zero] at hx
        exact False.elim ((good_radius_positive n).ne' hx.symm)
      · exact hy
    have hcoord : -I*k= -(goodRadius n:ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hkre,hkim]
    rw [hcoord]
    exact bank_kernel_cut p ell hell hσ (good_radius_positive n) X Y

theorem rectangle_weighted_envelope (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ (C A : ℝ),0<C ∧ 1≤A ∧ ∀ (n : ℕ) (σ : ℝ) (k : ℂ),
      (σ=1 ∨ σ= -1) → k.im≤0 → 0≤σ*k.re →
      (|k.re|=goodRadius n ∨ k.im= -goodRadius n) → A≤goodRadius n →
      ∀ T X Y : ℝ,‖integrand p ell hell σ T X Y k‖≤
        C/goodRadius n*Real.exp (-((T-(|X|+|Y|))*|k.im|)) := by
  obtain ⟨C,A,hC,hA,hbound⟩ := rectangle_full_green_bound p ell hell
  refine ⟨C,A,hC,hA,?_⟩
  intro n σ k hσ hi hr hside hlarge T X Y
  rw [rectangle_actual_integrand p ell hell n hσ hi hr hside T X Y,norm_mul,Complex.norm_exp]
  have hb := (hbound n σ k hσ hi hr hside hlarge X Y).2
  have he : (-I*k*(T:ℂ)).re=k.im*T := by simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq
  rw [abs_of_nonpos hi]
  calc
    _=C/goodRadius n*(Real.exp (k.im*T)*Real.exp (-k.im*(|X|+|Y|))) := by ring
    _=_ := by rw [←Real.exp_add];congr 2;ring

end RWZ.SpectralContourCompletion
