import RWZ.ActualFiniteSpectralContourKernel

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

/-- Explicit physical domain/source-W alternatives, not an analytic or
Cauchy conclusion supplied by the caller. -/
def RegularPoint (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (k : ℂ) : Prop :=
  0<k.im ∨ (0<σ*k.re ∧ ContinuedUP.fullW p ell hell σ (-I*k)≠0) ∨
    (k.re=0 ∧ k.im<0 ∧ -k.im∉possibleCutPoles p ell hell σ)

/-- Source-independent possible spectral singularities on the physical
closed bank. ALL unknown ordinary W zeros and ALL finite cut exclusions
are retained; at positive imaginary k the actual energy theorem applies. -/
def PossiblePoint (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (k : ℂ) : Prop :=
  k=0 ∨ (k.im≤0 ∧ ((k.re≠0 ∧ ContinuedUP.fullW p ell hell σ (-I*k)=0) ∨
    (k.re=0 ∧ -k.im∈possibleCutPoles p ell hell σ)))

theorem physical_bank_dictionary (σ : ℝ) (k : ℂ) :
    -I*k∈rayDampingDomain σ ↔ 0<σ*k.re := by
  have he : damping (-I*k) σ=(σ:ℂ)*k := by
    dsimp [damping,speed]
    ring_nf
    simp
  change 0<(damping (-I*k) σ).re ↔ _
  rw [he]
  simp [Complex.mul_re]

theorem regular_of_not_possible (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hbank : 0≤σ*k.re)
    (hnot : ¬PossiblePoint p ell hell σ k) : RegularPoint p ell hell σ k := by
  by_cases hu : 0<k.im
  · exact Or.inl hu
  have hi : k.im≤0 := le_of_not_gt hu
  by_cases hr : k.re=0
  · have hz : k≠0 := fun h => hnot (Or.inl h)
    have hilt : k.im<0 := lt_of_le_of_ne hi (by
      intro he
      exact hz (Complex.ext hr he))
    exact Or.inr (Or.inr ⟨hr,hilt,fun h => hnot (Or.inr ⟨hi,Or.inr ⟨hr,h⟩⟩)⟩)
  · have hσ0 : σ≠0 := by rcases hσ with rfl|rfl <;> norm_num
    have hprod : 0<σ*k.re := lt_of_le_of_ne hbank (mul_ne_zero hσ0 hr).symm
    exact Or.inr (Or.inl ⟨hprod,fun hw => hnot (Or.inr ⟨hi,Or.inl ⟨hr,hw⟩⟩)⟩)

/-- Native analytic regularity of the ACTUAL inverse-Bromwich integrand.
All physical columns, overlaps and nonzero UHP W are discharged internally. -/
theorem actual_integrand_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {k : ℂ}
    (hk : RegularPoint p ell hell σ k) : AnalyticAt ℂ (integrand p ell hell σ T X Y) k := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => -I*z) k := by fun_prop
  have hexp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-I*z*(T:ℂ))) k := by fun_prop
  apply hexp.mul
  rcases hk with hu|⟨hb,hw⟩|⟨hr,hi,hc⟩
  · exact (bank_kernel_upper_analytic p ell hell σ (by simpa using hu) X Y).comp hlin
  · exact (bank_kernel_strict_analytic p ell hell hσ
      ((physical_bank_dictionary σ k).mpr hb) hw X Y).comp hlin
  · have hn : 0< -k.im := neg_pos.mpr hi
    have he : -I*k = -((-k.im:ℝ):ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr]
    have ha : AnalyticAt ℂ (bankKernel p ell hell σ X Y) (-I*k) := by
      rw [he]
      exact bank_kernel_cut_analytic p ell hell hσ hn hc X Y
    exact ha.comp hlin

theorem actual_integrand_upper_same (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ τ : ℝ) (T X Y : ℝ) {k : ℂ} (hk : 0<k.im) :
    integrand p ell hell σ T X Y k=integrand p ell hell τ T X Y k := by
  have hs : 0<(-I*k).re := by simpa using hk
  simp only [integrand,bankKernel,if_pos hs]

theorem actual_integrand_cut (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {ν : ℝ} (hν : 0<ν) :
    integrand p ell hell σ T X Y (-I*(ν:ℂ))=
      Complex.exp ((-ν*T:ℝ):ℂ)*ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y := by
  have hs : -I*(-I*(ν:ℂ))= -(ν:ℂ) := by rw [←mul_assoc]; simp
  unfold integrand
  rw [hs,bank_kernel_cut p ell hell hσ hν]
  congr 2
  push_cast
  ring

end RWZ.ActualFiniteSpectralContour
