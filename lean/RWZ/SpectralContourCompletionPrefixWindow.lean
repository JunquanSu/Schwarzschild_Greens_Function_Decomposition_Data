import RWZ.SpectralContourCompletionPrefixSum
import RWZ.LowFrequencyAmplitudeBankArcWindow

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

/-- The frozen actual whole-bank window ALREADY includes nonzero source W.
Only its axial conclusion is needed because strict source-W parity was
proved separately. No new low-frequency matching premise is introduced. -/
theorem actual_common_strict_origin_window (ell : ℕ) (hell : 2≤ell) :
    ∃ρ : ℝ,0<ρ ∧ ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → k≠0 → ‖k‖≤ρ →
      0≤σ*k.re → ContinuedUP.fullW .axial ell hell σ (-I*k)≠0 := by
  obtain ⟨r₁,h₁,_,g₁⟩ := low_frequency_amplitude_bank_actual_green_window .axial ell hell (Or.inl rfl) 0 0
  obtain ⟨r₂,h₂,_,g₂⟩ := low_frequency_amplitude_bank_actual_green_window .axial ell hell (Or.inr rfl) 0 0
  refine ⟨min r₁ r₂,lt_min h₁ h₂,?_⟩
  intro σ k hσ hk hn hd
  have hs : -I*k≠0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hk
  have he : (damping (-I*k) σ).re=σ*k.re := by
    simp [damping,speed,Complex.mul_re,Complex.mul_im]
    ring
  rcases hσ with rfl|rfl
  · exact (g₁ _ hs (by simpa only [norm_mul,norm_neg,norm_I,one_mul] using hn.trans (min_le_left _ _))
      (by rw [he];exact hd)).1
  · exact (g₂ _ hs (by simpa only [norm_mul,norm_neg,norm_I,one_mul] using hn.trans (min_le_right _ _))
      (by rw [he];exact hd)).1

theorem actual_small_origin_has_no_strict_possible (ell : ℕ) (hell : 2≤ell) :
    ∃ε₀ : ℝ,0<ε₀ ∧ ε₀<1/8 ∧ ∀ε : ℝ,ε≤ε₀ →
      ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → k∈originBox ε →
        0<σ*k.re → ¬AllPossible ell hell k := by
  obtain ⟨ρ,hρ,hW⟩ := actual_common_strict_origin_window ell hell
  let ε₀ := min (ρ/4) (1/16:ℝ)
  have hε : 0<ε₀ := lt_min (by positivity) (by norm_num)
  refine ⟨ε₀,hε,by dsimp [ε₀];linarith [min_le_right (ρ/4) (1/16:ℝ)],?_⟩
  intro ε hsmall σ k hσ hk hs hp
  have hk0 : k≠0 := by intro he;subst k;simp at hs
  have hnorm : ‖k‖≤ρ := by
    have hN := Complex.norm_le_abs_re_add_abs_im k
    have hcap : ε≤ρ/4 := hsmall.trans (min_le_left _ _)
    linarith [hk.1,hk.2]
  exact hW σ k hσ hk0 hnorm hs.le (all_possible_strict_source ell hell hσ hs hp).2

end RWZ.SpectralContourCompletion
