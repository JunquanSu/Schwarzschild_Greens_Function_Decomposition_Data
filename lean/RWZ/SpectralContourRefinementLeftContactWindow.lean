import RWZ.SpectralContourRefinementLeftContactGeometry

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory ExteriorJost
open scoped Topology

/-- Existing coefficient-defined left reflection, with literal Fourier
weight. It is NOT defined by subtracting a prescribed full kernel. -/
noncomputable def weightedReflectedK (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*ReflectedLowerContours.leftKernel p ell hell σ (-I*k) X Y

theorem actual_small_left_split (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    ∃ ε : ℝ,0<ε ∧ ε<1/4 ∧ ∀ (σ : ℝ), (σ=1 ∨ σ= -1) →
      ∀ k : ℂ,k≠0 → ‖k‖≤ε → 0≤σ*k.re →
        ActualFiniteSpectralContour.integrand p ell hell σ T X Y k=
          HorizonOriginDirect.weightedDirectK p ell hell T X Y k+
            weightedReflectedK p ell hell σ T X Y k := by
  obtain ⟨r₁,h₁,h₁q,g₁⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inl rfl) X Y
  obtain ⟨r₂,h₂,h₂q,g₂⟩ := low_frequency_amplitude_bank_actual_green_window p ell hell (Or.inr rfl) X Y
  refine ⟨min r₁ r₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁q,?_⟩
  intro σ hσ k hk hn hd
  let s : ℂ := -I*k
  have hs : s≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  have hsn : ‖s‖≤min r₁ r₂ := by simpa only [s,norm_mul,norm_neg,norm_I,one_mul] using hn
  have hsmall : ‖s‖<(1/4:ℝ) := hsn.trans_lt ((min_le_left _ _).trans_lt h₁q)
  have hnon : HorizonNonresonant s := GreenKernel.ClosedContinuation.strip_nonresonant s (by
    have := (abs_le.mp (Complex.abs_re_le_norm s)).1;linarith)
  have hm : HorizonNonresonant (-s) := GreenKernel.ClosedContinuation.strip_nonresonant (-s) (by
    have := (abs_le.mp (Complex.abs_re_le_norm s)).2;simp only [Complex.neg_re];linarith)
  have hD : (damping s σ).re=σ*k.re := by
    dsimp [s]
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
    ring
  have hw : ContinuedUP.fullW p ell hell σ s≠0 := by
    rcases hσ with rfl|rfl
    · exact (g₁ s hs (hsn.trans (min_le_left _ _)) (by rw [hD];exact hd)).1
    · exact (g₂ s hs (hsn.trans (min_le_right _ _)) (by rw [hD];exact hd)).1
  have he := ReflectedLowerContours.left_eq_full_sub_direct p ell hell σ hs hnon hm hw X Y
  unfold ActualFiniteSpectralContour.integrand
  rw [actual_closed_bank_kernel p ell hell hσ hk hd]
  dsimp [weightedReflectedK,HorizonOriginDirect.weightedDirectK,horizonDirectSplitK]
  change Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ s X Y=
    Complex.exp (-I*k*(T:ℂ))*horizonDirectSplit (horizonArcExpansion p ell hell) s X Y+
      Complex.exp (-I*k*(T:ℂ))*ReflectedLowerContours.leftKernel p ell hell σ s X Y
  rw [he]
  ring

end RWZ.SpectralContourRefinement.LeftContact
