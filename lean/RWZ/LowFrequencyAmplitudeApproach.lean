import RWZ.LowFrequencyAmplitudeActual

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_actual_state_along (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) {α : Type*} {l : Filter α} {s : α → ℂ}
    (hsector : ∀ a, lowFrequencyAmplitudeSector ell (s a)) (ht : Tendsto s l (𝓝 0))
    (hbank : ∀ᶠ a in l, s a ≠ 0 ∧ 0 ≤ (damping (s a) σ).re) :
    Tendsto (fun a => (s a)^ell • ContinuedUP.state p ell σ (s a) X) l
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  let a : α → LowFrequencyAmplitudeCone ell := fun x => ⟨s x,hsector x⟩
  have ha : Tendsto a l (𝓝 (lowFrequencyAmplitudeConeZero ell)) := tendsto_subtype_rng.mpr ht
  have hb : Tendsto a l
      (𝓝[{b : LowFrequencyAmplitudeCone ell | b.val ≠ 0 ∧ 0 ≤ (damping b.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell)) := tendsto_nhdsWithin_iff.mpr ⟨ha,hbank⟩
  exact (low_frequency_amplitude_actual_state_limit p ell hell hσ X).comp hb

theorem low_frequency_amplitude_actual_positive_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun s : ℝ => (s:ℂ)^ell • ContinuedUP.state p ell σ (s:ℂ) X) (𝓝[>] 0)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  let f := fun s : ℝ => ((max s 0:ℝ):ℂ)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using ((Complex.continuous_ofReal.comp
      (continuous_id.max (continuous_const (y:=(0:ℝ))))).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≠ 0 ∧ 0 ≤ (damping (f s) σ).re := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    simp only [f,max_eq_left hs.le]
    exact ⟨Complex.ofReal_ne_zero.mpr hs.ne',by simp [damping,speed,Complex.mul_re]⟩
  have h := low_frequency_amplitude_actual_state_along p ell hell hσ X
    (fun s => low_frequency_amplitude_sector_positive_real ell (le_max_right s 0)) ht hb
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp only [f,max_eq_left hs.le]

/-- Each actual bank cone contains nonreal directions with strictly
positive damping. Thus the complex-sector claim is nonvacuous. -/
theorem low_frequency_amplitude_nonreal_bank_direction (ell : ℕ)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∃ w : ℂ, lowFrequencyAmplitudeSector ell w ∧ w.re=1 ∧ w.im ≠ 0 ∧ 0 < (damping w σ).re := by
  let f := fun t : ℝ => (1:ℂ)-(t:ℂ)*(σ:ℂ)*Complex.I
  have hc : Continuous f := by fun_prop
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [f] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hp := ht.eventually (low_frequency_amplitude_sector_nhds_one ell)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ lowFrequencyAmplitudeSector ell (f t) := by
    filter_upwards [self_mem_nhdsWithin,hp] with t ht hs
    exact ⟨ht,hs⟩
  obtain ⟨t,htpos,hs⟩ := hh.exists
  refine ⟨f t,hs,?_,?_,?_⟩
  · simp [f,Complex.mul_re,Complex.mul_im]
  · rcases hσ with rfl|rfl <;> simpa [f,Complex.mul_re,Complex.mul_im] using htpos.ne'
  · rcases hσ with rfl|rfl <;> simpa [f,damping,speed,Complex.mul_re,Complex.mul_im] using htpos

end RWZ
