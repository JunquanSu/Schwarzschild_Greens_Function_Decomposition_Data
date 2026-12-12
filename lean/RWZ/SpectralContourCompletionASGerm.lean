import RWZ.ActualFiniteSpectralContourKernel
import RWZ.GeneralASWalkEvaluationKernelFiniteParts

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex ExteriorJost
open scoped Topology

noncomputable def kStar (ell : ℕ) : ℂ := I*waeAS ell

def kSide (σ : ℝ) : Set ℂ := {k | 0<σ*k.re}

noncomputable def asResidueS (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ := by
  classical
  exact if p=.axial then 0 else waeZResidue ell X Y

/-- The actual all-integer AS analytic numerator transported to k,
including the Fourier weight and the exact inverse Jacobian i.
This filled numerator is not an assigned value of the singular kernel. -/
noncomputable def asNumerator (p : Parity) (ell : ℕ) (σ T X Y : ℝ) (k : ℂ) : ℂ := by
  classical
  exact if p=.axial then
    (k-kStar ell)*Complex.exp (-I*k*(T:ℂ))*waeRWGerm ell σ X Y (-I*k)
  else I*Complex.exp (-I*k*(T:ℂ))*waePolarNumerator ell σ X Y (-I*k)

theorem frequency_at_star (ell : ℕ) : -I*kStar ell=waeAS ell := by
  unfold kStar
  rw [←mul_assoc]
  norm_num

theorem k_star_real (ell : ℕ) : (kStar ell).re=0 := by
  simp [kStar,waeAS,Complex.mul_re]

theorem k_side_frequency {σ : ℝ} {k : ℂ} (hk : k∈kSide σ) :
    -I*k∈rayDampingDomain σ := by
  change 0<(damping (-I*k) σ).re
  simpa [damping,speed,Complex.mul_re,Complex.mul_im,mul_comm] using hk

theorem k_side_ne_star (ell : ℕ) {σ : ℝ} {k : ℂ} (hk : k∈kSide σ) : k≠kStar ell := by
  intro he
  change 0<σ*k.re at hk
  rw [he,k_star_real,mul_zero] at hk
  exact (lt_irrefl 0) hk

theorem frequency_side_tendsto (ell : ℕ) (σ : ℝ) :
    Tendsto (fun k : ℂ => -I*k) (𝓝[kSide σ] (kStar ell))
      (𝓝[rayDampingDomain σ] (waeAS ell)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc : Continuous (fun k : ℂ => -I*k) := continuous_const.mul continuous_id
    have h := (hc.tendsto (kStar ell)).mono_left
      (nhdsWithin_le_nhds (s:=kSide σ))
    simpa only [frequency_at_star] using h
  · filter_upwards [self_mem_nhdsWithin] with k hk
    exact k_side_frequency hk

theorem as_numerator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    AnalyticAt ℂ (asNumerator p ell σ T X Y) (kStar ell) := by
  have hlin : AnalyticAt ℂ (fun k : ℂ => -I*k) (kStar ell) := by fun_prop
  have hexp : AnalyticAt ℂ (fun k : ℂ => Complex.exp (-I*k*(T:ℂ))) (kStar ell) := by fun_prop
  cases p with
  | axial =>
    have hG := (wae_rw_germ_analytic ell hell hσ X Y).comp_of_eq' hlin (frequency_at_star ell)
    have he : asNumerator .axial ell σ T X Y=(fun k => (k-kStar ell)*Complex.exp (-I*k*(T:ℂ))*waeRWGerm ell σ X Y (-I*k)) := by
      funext k
      exact if_pos rfl
    rw [he]
    exact ((analyticAt_id.sub analyticAt_const).mul hexp).mul hG
  | polar =>
    have hG := (wae_polar_numerator_analytic ell hell hσ X Y).comp_of_eq' hlin (frequency_at_star ell)
    have he : asNumerator .polar ell σ T X Y=(fun k => I*Complex.exp (-I*k*(T:ℂ))*waePolarNumerator ell σ X Y (-I*k)) := by
      funext k
      exact if_neg (show Parity.polar≠Parity.axial from by intro h;cases h)
    rw [he]
    exact (analyticAt_const.mul hexp).mul hG

theorem as_numerator_at_star (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    asNumerator p ell σ T X Y (kStar ell)=
      I*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y := by
  cases p with
  | axial => simp [asNumerator,asResidueS]
  | polar =>
    simp only [asNumerator,asResidueS,reduceCtorEq,if_false,frequency_at_star,
      wae_polar_numerator_at_AS ell hell hσ X Y]

/-- Actual physical-bank overlap, on a genuine punctured lateral
neighborhood. The source W and physical normalization are inherited from
the proved whole-kernel formulas, not caller assumptions. -/
theorem actual_as_numerator_overlap (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    (fun k => ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)=ᶠ[
      𝓝[kSide σ] (kStar ell)] (fun k => asNumerator p ell σ T X Y k/(k-kStar ell)) := by
  have hfreq := frequency_side_tendsto ell σ
  cases p with
  | axial =>
    filter_upwards [hfreq.eventually (wae_rw_germ_eventually ell hell hσ X Y),self_mem_nhdsWithin] with k hG hk
    have hn := sub_ne_zero.mpr (k_side_ne_star ell hk)
    unfold ActualFiniteSpectralContour.integrand
    rw [ActualFiniteSpectralContour.bank_kernel_ordinary .axial ell hell hσ (k_side_frequency hk),←hG]
    simp only [asNumerator,if_pos rfl]
    field_simp [hn]
    ring
  | polar =>
    filter_upwards [hfreq.eventually (wae_polar_numerator_eventually ell hell hσ X Y),self_mem_nhdsWithin] with k hG hk
    have hn := sub_ne_zero.mpr (k_side_ne_star ell hk)
    have hf : -I*k-waeAS ell= -I*(k-kStar ell) := by
      rw [mul_sub,frequency_at_star]
    unfold ActualFiniteSpectralContour.integrand
    rw [ActualFiniteSpectralContour.bank_kernel_ordinary .polar ell hell hσ (k_side_frequency hk)]
    simp only [asNumerator,reduceCtorEq,if_false]
    rw [hG,hf]
    field_simp [hn]
    ring_nf
    norm_num
    ring

/-- The actual Fourier-weighted k-residue at AS. The right/left
physical domains are retained; raw resonant assignments do not enter.
Polar has the genuine nonzero residue, while RW has zero coefficient. -/
theorem actual_as_k_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-kStar ell)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)
      (𝓝[kSide σ] (kStar ell))
      (𝓝 (I*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y)) := by
  have h := ((as_numerator_analytic p ell hell hσ T X Y).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=kSide σ))
  rw [as_numerator_at_star p ell hell hσ T X Y] at h
  apply h.congr'
  filter_upwards [actual_as_numerator_overlap p ell hell hσ T X Y,self_mem_nhdsWithin] with k he hk
  rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr (k_side_ne_star ell hk))]

end RWZ.SpectralContourCompletion
