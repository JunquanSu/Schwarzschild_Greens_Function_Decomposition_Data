import RWZ.ActualFiniteSpectralContourKernel
import RWZ.NonASStripIncidence
import RWZ.SpectralContourCompletionRegularArc

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex HorizonCutCancellation
open scoped Topology

noncomputable def latticeK (N : ℕ) : ℂ := I*latticePoint N

theorem frequency_at_lattice (N : ℕ) : -I*latticeK N=latticePoint N := by
  unfold latticeK
  rw [←mul_assoc]
  norm_num

theorem frequency_lattice_punctured (N : ℕ) :
    Tendsto (fun k : ℂ => -I*k) (𝓝[≠] (latticeK N)) (𝓝[≠] (latticePoint N)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : Continuous (fun k : ℂ => -I*k) := continuous_const.mul continuous_id
    simpa only [frequency_at_lattice] using (hc.tendsto (latticeK N)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with k hk
    intro he
    have hh : -I*k= -I*latticeK N := he.trans (frequency_at_lattice N).symm
    exact hk (mul_left_cancel₀ (by norm_num : (-I:ℂ)≠0) hh)

noncomputable def latticeFilled (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (N : ℕ) (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*clearedKernel p ell hell σ N (-I*k) X Y

/-- The worker's ALL-integer actual extension is transported to the
weighted physical k integrand. No raw assigned center is declared analytic. -/
theorem actual_nonAS_lattice_chart (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N)
    (hAS : N≠removableASIndex ell) (T X Y : ℝ) :
    AnalyticAt ℂ (latticeFilled p ell hell σ N T X Y) (latticeK N) ∧
      ActualFiniteSpectralContour.integrand p ell hell σ T X Y=ᶠ[𝓝[≠] (latticeK N)]
        latticeFilled p ell hell σ N T X Y := by
  obtain ⟨ha,heq⟩ := NonASStripIncidence.actual_nonAS_green_extension p ell hell hσ hN hAS X Y
  have hl : AnalyticAt ℂ (fun k : ℂ => -I*k) (latticeK N) := by fun_prop
  have hclear := ha.comp_of_eq' hl (frequency_at_lattice N)
  have hexp : AnalyticAt ℂ (fun k : ℂ => Complex.exp (-I*k*(T:ℂ))) (latticeK N) := by fun_prop
  refine ⟨hexp.mul hclear,?_⟩
  have hneg : (latticePoint N).re<0 := by
    rw [lattice_real_coordinate]
    simp only [Complex.neg_re,Complex.ofReal_re]
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    linarith
  have hc : Continuous (fun k : ℂ => (-I*k).re) := Complex.continuous_re.comp (continuous_const.mul continuous_id)
  have hne : ∀ᶠ k : ℂ in 𝓝 (latticeK N),(-I*k).re<0 := by
    have hkneg : (-I*latticeK N).re<0 := by rw [frequency_at_lattice];exact hneg
    exact (hc.tendsto (latticeK N)).eventually (eventually_lt_nhds hkneg)
  filter_upwards [(frequency_lattice_punctured N).eventually heq,nhdsWithin_le_nhds hne] with k hk hkr
  change clearedKernel p ell hell σ N (-I*k) X Y=FrequencyContourMeromorphic.germGreen p ell hell σ (-I*k) X Y at hk
  unfold ActualFiniteSpectralContour.integrand ActualFiniteSpectralContour.bankKernel latticeFilled
  rw [if_neg (not_lt_of_ge hkr.le),hk]

end RWZ.SpectralContourCompletion
