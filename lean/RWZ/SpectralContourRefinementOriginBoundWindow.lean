import RWZ.SpectralContourRefinementOriginPhysical
import RWZ.LowFrequencyAmplitudeBankArcWindow

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour ExteriorJost
open scoped Topology BigOperators

/-- The actual bank family equals the continued physical Green kernel on
EVERY nonzero point of the closed compatible k-bank, including both axes. -/
theorem actual_closed_bank_kernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hk : k≠0)
    (hd : 0≤σ*k.re) (X Y : ℝ) :
    bankKernel p ell hell σ X Y (-I*k)=ContinuedUP.green p ell hell σ (-I*k) X Y := by
  have hD : (damping (-I*k) σ).re=σ*k.re := by
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
    ring
  by_cases hu : 0<k.im
  · have hs : 0<(-I*k).re := by simpa using hu
    rw [bank_kernel_upper p ell hell σ hs]
    exact (ContinuedUP.green_UHP_eq p ell hell hσ hs (by rw [hD];exact hd) X Y).symm
  · by_cases hs : 0<σ*k.re
    · exact bank_kernel_ordinary p ell hell hσ (by change 0<(damping (-I*k) σ).re;rw [hD];exact hs) X Y
    · have hz : σ*k.re=0 := le_antisymm (le_of_not_gt hs) hd
      have hr : k.re=0 := by rcases hσ with rfl|rfl <;> simpa using hz
      have hn : k.im≠0 := by intro he;apply hk;exact Complex.ext hr he
      have hi : k.im<0 := lt_of_le_of_ne (le_of_not_gt hu) hn
      have he : -I*k=-((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
      rw [he]
      exact bank_kernel_cut p ell hell hσ (by linarith) X Y

/-- Actual, physical outputs. The caller supplies no uniform Green bound,
nonzero Wronskian, analytic window, or matching assumption. -/
theorem actual_full_integrand_origin_window (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ ρ K : ℝ, 0<ρ ∧ ρ<1 ∧ 0<K ∧ ∀ (σ : ℝ), (σ=1 ∨ σ= -1) →
      ∀ k : ℂ, k≠0 → ‖k‖≤ρ → 0≤σ*k.re →
        ‖integrand p ell hell σ T X Y k‖≤K := by
  obtain ⟨r₁,h₁,h₁q,g₁⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inl rfl) X Y
  obtain ⟨r₂,h₂,h₂q,g₂⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inr rfl) X Y
  let ρ := min r₁ r₂
  let K := Real.exp |T| *(‖staticInfinityGreen p ell hell X Y‖+1)
  have hρ : 0<ρ := lt_min h₁ h₂
  refine ⟨ρ,K,hρ,by dsimp [ρ];linarith [min_le_left r₁ r₂],?_,?_⟩
  · exact mul_pos (Real.exp_pos _) (by positivity)
  intro σ hσ k hk hn hd
  have hD : (damping (-I*k) σ).re=σ*k.re := by
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
    ring
  have hs : -I*k≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  have hsn : ‖-I*k‖=‖k‖ := by simp
  have hg : ‖ContinuedUP.green p ell hell σ (-I*k) X Y‖≤‖staticInfinityGreen p ell hell X Y‖+1 := by
    rcases hσ with rfl|rfl
    · exact (g₁ _ hs (by rw [hsn];exact hn.trans (min_le_left _ _)) (by rw [hD];exact hd)).2
    · exact (g₂ _ hs (by rw [hsn];exact hn.trans (min_le_right _ _)) (by rw [hD];exact hd)).2
  have hk1 : ‖k‖≤1 := hn.trans (by dsimp [ρ];linarith [min_le_left r₁ r₂])
  have hex : ‖Complex.exp (-I*k*(T:ℂ))‖≤Real.exp |T| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have him : |k.im|≤1 := (Complex.abs_im_le_norm k).trans hk1
    calc
      (-I*k*(T:ℂ)).re=k.im*T := by simp [Complex.mul_re,Complex.mul_im]
      _ ≤ |k.im*T| := le_abs_self _
      _ = |k.im| *|T| := abs_mul _ _
      _ ≤ 1*|T| := mul_le_mul_of_nonneg_right him (abs_nonneg _)
      _ = |T| := one_mul _
  rw [integrand,norm_mul,actual_closed_bank_kernel p ell hell hσ hk hd]
  exact mul_le_mul hex hg (norm_nonneg _) (Real.exp_pos _).le

end RWZ.SpectralContourRefinement
