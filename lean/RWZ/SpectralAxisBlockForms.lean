import RWZ.SpectralAxisBlockFrequency
import RWZ.NIAGlobalAS

namespace RWZ.SpectralAxisBlock
open Set Filter Complex ExteriorJost ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology

/-- A derived local regular part with a specified simple coefficient.
Physical consumers below construct it; no caller supplies this premise. -/
def LocalForm (f : ℂ→ℂ) (a β : ℂ) : Prop :=
  ∃H : ℂ→ℂ,AnalyticAt ℂ H a ∧ f=ᶠ[𝓝[≠] a] (fun k=>H k+β*(k-a)⁻¹)

theorem actual_AS_regular_form (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    LocalForm (integrand p ell hell σ T X Y) (kStar ell)
      (I*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y) := by
  let A := SpectralContourCompletion.asNumerator p ell σ T X Y
  have hA := as_numerator_analytic p ell hell hσ T X Y
  refine ⟨dslope A (kStar ell),NIAGlobal.analytic_dslope hA,?_⟩
  filter_upwards [actual_AS_k_extension p ell hell hσ T X Y,self_mem_nhdsWithin] with k hk hn
  rw [hk,dslope_of_ne _ hn,slope_def_field]
  change A k/(k-kStar ell)=(A k-A (kStar ell))/(k-kStar ell)+_
  rw [show A (kStar ell)=I*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y from
    as_numerator_at_star p ell hell hσ T X Y]
  field_simp [sub_ne_zero.mpr hn]

theorem actual_nonAS_regular_form (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hne : v≠darbouxGamma (multipoleL ell))
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    LocalForm (integrand p ell hell σ T X Y) (cutPoint v) 0 := by
  obtain ⟨H,hA,hE⟩ := actual_nonAS_k_extension p ell hell hv hne hσ T X Y
  refine ⟨H,hA,?_⟩
  simpa only [zero_mul,add_zero] using hE.symm

theorem cut_point_AS (ell : ℕ) : cutPoint (darbouxGamma (multipoleL ell))=kStar ell := by
  simp [cutPoint,kStar,waeAS,Complex.ofReal_neg,mul_neg,neg_mul]

/-- Every positive cut center has two actual regular parts and ONE common
coefficient. Generic centers have coefficient0; the actual AS coefficient
and its s/k/Fourier factors are retained. -/
theorem actual_common_local_forms (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (T X Y : ℝ) :
    ∃β : ℂ,
      (v=darbouxGamma (multipoleL ell)→β=I*Complex.exp (-(v:ℂ)*(T:ℂ))*asResidueS p ell X Y) ∧
      (v≠darbouxGamma (multipoleL ell)→β=0) ∧
      LocalForm (integrand p ell hell 1 T X Y) (cutPoint v) β ∧
      LocalForm (integrand p ell hell (-1) T X Y) (cutPoint v) β := by
  by_cases he : v=darbouxGamma (multipoleL ell)
  · subst v
    refine ⟨I*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y,?_,?_,?_,?_⟩
    · intro _
      rfl
    · exact fun h=>(h rfl).elim
    · rw [cut_point_AS]
      exact actual_AS_regular_form p ell hell (Or.inl rfl) T X Y
    · rw [cut_point_AS]
      exact actual_AS_regular_form p ell hell (Or.inr rfl) T X Y
  · exact ⟨0,fun h=>(he h).elim,fun _=>rfl,
      actual_nonAS_regular_form p ell hell hv he (Or.inl rfl) T X Y,
      actual_nonAS_regular_form p ell hell hv he (Or.inr rfl) T X Y⟩

end RWZ.SpectralAxisBlock
