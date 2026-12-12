import RWZ.SpectralContourRemovalMeromorphic
import RWZ.ActualFiniteSpectralContour

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex ExteriorJost ActualFiniteSpectralContour
open scoped Topology

/-- Actual meromorphy at a finite negative-imaginary cut point. The
chosen bank germ is retained; raw pole-center assignments are harmless
because meromorphy is a punctured-neighborhood statement. -/
theorem actual_cut_integrand_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0<ν) (T X Y : ℝ) :
    MeromorphicAt (integrand p ell hell σ T X Y) (-I*(ν:ℂ)) := by
  have heq : -I*(-I*(ν:ℂ))= -(ν:ℂ) := by ring_nf;simp
  have hm : MeromorphicAt (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))*
      FrequencyContourMeromorphic.germGreen p ell hell σ (-I*k) X Y) (-I*(ν:ℂ)) := by
    have hs : MeromorphicAt (fun s : ℂ=>Complex.exp (s*(T:ℂ))*
        FrequencyContourMeromorphic.germGreen p ell hell σ s X Y) (-I*(-I*(ν:ℂ))) := by
      rw [heq]
      exact FrequencyContourMeromorphic.actual_weighted_green_meromorphic p ell hell hσ hν T X Y
    exact horizon_meromorphic_linear_comp
      (f:=fun s : ℂ=>Complex.exp (s*(T:ℂ))*FrequencyContourMeromorphic.germGreen p ell hell σ s X Y)
      (-I) (-I*(ν:ℂ)) (by simp) hs
  have hcenter : (-I*(-I*(ν:ℂ))).re<0 := by rw [heq];simpa using neg_neg_of_pos hν
  have hc : Continuous (fun k : ℂ=>(-I*k).re) := by fun_prop
  have hr := hc.continuousAt.eventually (eventually_lt_nhds hcenter)
  have he : (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))*
      FrequencyContourMeromorphic.germGreen p ell hell σ (-I*k) X Y)
      =ᶠ[𝓝 (-I*(ν:ℂ))] integrand p ell hell σ T X Y := by
    filter_upwards [hr] with k hk
    unfold integrand bankKernel
    rw [if_neg (not_lt_of_ge hk.le)]
  exact hm.congr (he.filter_mono nhdsWithin_le_nhds)

/-- Actual full integrand is meromorphic at every nonzero point of a
closed physical bank. This includes finite cut-axis centers, without
assuming nonzero W or excluding the genuine polar AS pole. -/
theorem actual_closed_bank_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {k : ℂ}
    (hk : 0≤σ*k.re) (hk0 : k≠0) :
    MeromorphicAt (integrand p ell hell σ T X Y) k := by
  by_cases hu : 0<k.im
  · exact (actual_integrand_analytic p ell hell hσ T X Y (Or.inl hu)).meromorphicAt
  by_cases hs : 0<σ*k.re
  · exact SpectralContourPole.actual_integrand_meromorphic p ell hell hσ T X Y hs
  have hr : k.re=0 := by
    have hz := le_antisymm (le_of_not_gt hs) hk
    rcases hσ with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hz <;> linarith
  have hi : k.im<0 := by
    apply lt_of_le_of_ne (le_of_not_gt hu)
    intro he
    exact hk0 (Complex.ext hr he)
  have he : k= -I*((-k.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
  rw [he]
  exact actual_cut_integrand_meromorphic p ell hell hσ (neg_pos.mpr hi) T X Y

end RWZ.SpectralContourRemoval
