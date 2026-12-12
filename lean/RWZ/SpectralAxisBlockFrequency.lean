import RWZ.NonLatticeCutPole
import RWZ.NIAGlobalSideIdentity
import RWZ.SpectralContourCompletionASGerm
import RWZ.SpectralContourRemovalFrequency

namespace RWZ.SpectralAxisBlock
open Set Filter Complex ExteriorJost ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology

noncomputable def cutPoint (v : ℝ) : ℂ := -I*(v:ℂ)

theorem cut_point_frequency (v : ℝ) : -I*cutPoint v= -(v:ℂ) := by
  unfold cutPoint
  ring_nf
  norm_num

theorem cut_point_components (v : ℝ) : (cutPoint v).re=0 ∧ (cutPoint v).im= -v := by
  simp [cutPoint,Complex.mul_re,Complex.mul_im]

theorem cut_frequency_punctured (v : ℝ) :
    Tendsto (fun k : ℂ=>-I*k) (𝓝[≠] (cutPoint v)) (𝓝[≠] (-(v:ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [cut_point_frequency] using
      (by fun_prop : Continuous (fun k : ℂ=>-I*k)).continuousAt.tendsto.mono_left
        (show 𝓝[≠] (cutPoint v)≤𝓝 (cutPoint v) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with k hk
    change -I*k≠-(v:ℂ)
    rw [←cut_point_frequency]
    exact fun he=>hk (mul_left_cancel₀ (by simp : (-I:ℂ)≠0) he)

/-- Actual non-AS weighted k-kernel extension, including correctly filled
lattice centers. The raw center need not agree. -/
theorem actual_nonAS_k_extension (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hne : v≠darbouxGamma (multipoleL ell))
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∃H : ℂ→ℂ,AnalyticAt ℂ H (cutPoint v) ∧
      H=ᶠ[𝓝[≠] (cutPoint v)] integrand p ell hell σ T X Y := by
  obtain ⟨G,hG,hE⟩ := NonLatticeCutPole.actual_positive_nonAS_green_extension p ell hell hv hne hσ X Y
  have hlin : AnalyticAt ℂ (fun k : ℂ=>-I*k) (cutPoint v) := by fun_prop
  have hGa : AnalyticAt ℂ (fun k : ℂ=>G (-I*k)) (cutPoint v) :=
    hG.comp_of_eq' hlin (cut_point_frequency v)
  let H : ℂ→ℂ := fun k=>Complex.exp (-I*k*(T:ℂ))*G (-I*k)
  refine ⟨H,(by fun_prop : AnalyticAt ℂ (fun k : ℂ=>Complex.exp (-I*k*(T:ℂ))) (cutPoint v)).mul hGa,?_⟩
  have hr : ∀ᶠk in 𝓝 (cutPoint v),(-I*k).re<0 := by
    have hc : Continuous (fun k : ℂ=>(-I*k).re) := by fun_prop
    have hn : (-I*cutPoint v).re<0 := by
      rw [cut_point_frequency]
      simpa using neg_neg_of_pos hv
    exact (hc.tendsto (cutPoint v)).eventually (eventually_lt_nhds hn)
  filter_upwards [hE.comp_tendsto (cut_frequency_punctured v),
    nhdsWithin_le_nhds hr] with k he hk
  dsimp only [Function.comp_def] at he
  unfold H integrand bankKernel
  rw [if_neg (not_lt_of_ge hk.le),he]

theorem AS_side_neBot (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    NeBot (𝓝[kSide σ] (kStar ell)) := by
  letI : NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) :=
    strict_boundary_filter_neBot hσ (le_of_eq (wae_as_damping ell hell hσ).symm)
  have hT : Tendsto (fun s : ℂ=>I*s) (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝[kSide σ] (kStar ell)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (by fun_prop : Continuous (fun s : ℂ=>I*s)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0<σ*(I*s).re
      change 0<(damping s σ).re at hs
      simpa [damping,speed,Complex.mul_re,Complex.mul_im,mul_comm] using hs
  exact hT.neBot

/-- The actual Fourier-weighted AS chart holds on the WHOLE punctured
k-germ, not just as a lateral-axis limit. -/
theorem actual_AS_k_extension (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    integrand p ell hell σ T X Y=ᶠ[𝓝[≠] (kStar ell)]
      (fun k=>SpectralContourCompletion.asNumerator p ell σ T X Y k/(k-kStar ell)) := by
  letI := AS_side_neBot ell hell hσ
  have hm : MeromorphicAt (integrand p ell hell σ T X Y) (kStar ell) := by
    simpa only [kStar,waeAS,Complex.ofReal_neg,mul_neg,neg_mul] using
      SpectralContourRemoval.actual_cut_integrand_meromorphic p ell hell hσ
        (special_gamma_positive (multipole_L_bound ell hell)) T X Y
  have hq : MeromorphicAt (fun k=>SpectralContourCompletion.asNumerator p ell σ T X Y k/(k-kStar ell)) (kStar ell) :=
    (as_numerator_analytic p ell hell hσ T X Y).meromorphicAt.div'
      (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hz : (fun k=>integrand p ell hell σ T X Y k-
      SpectralContourCompletion.asNumerator p ell σ T X Y k/(k-kStar ell))=ᶠ[𝓝[kSide σ] (kStar ell)] (fun _=>0) := by
    filter_upwards [actual_as_numerator_overlap p ell hell hσ T X Y] with k hk
    exact sub_eq_zero.mpr hk
  have he := NIAGlobal.meromorphic_zero_of_side (hm.sub' hq)
    (show kStar ell∉kSide σ by simp [kSide,k_star_real]) hz
  filter_upwards [he] with k hk
  exact sub_eq_zero.mp hk

end RWZ.SpectralAxisBlock
