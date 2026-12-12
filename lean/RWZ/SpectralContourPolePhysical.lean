import RWZ.SpectralContourPolePrincipal
import RWZ.PhysicalBankMeromorphicFrequency
import RWZ.ActualFiniteSpectralContourKernel

namespace RWZ.SpectralContourPole
open Set Filter Metric Complex ExteriorJost
open scoped Topology BigOperators

/-- Meromorphy of the literal finite-contour integrand on an actual
strict bank, including its physical UHP overlap. This conclusion does
not assume a source-W lower bound or a simple spectral zero. -/
theorem actual_integrand_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    MeromorphicAt (ActualFiniteSpectralContour.integrand p ell hell σ T X Y) a := by
  have hf := PhysicalBankMeromorphic.actual_k_integrand_meromorphic p ell hell hσ T X Y a ha
  have hopen : IsOpen {k : ℂ | 0<σ*k.re} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have he : (fun k : ℂ => Complex.exp (-I*k*(T:ℂ))*ContinuedUP.green p ell hell σ (-I*k) X Y)
      =ᶠ[𝓝 a] ActualFiniteSpectralContour.integrand p ell hell σ T X Y := by
    filter_upwards [hopen.mem_nhds ha] with k hk
    unfold ActualFiniteSpectralContour.integrand
    rw [ActualFiniteSpectralContour.bank_kernel_ordinary p ell hell hσ
      ((PhysicalBankMeromorphic.physical_k_bank_dictionary σ k).mpr hk) X Y]
  exact hf.congr (he.filter_mono nhdsWithin_le_nhds)

/-- Explicit finite Laurent principal part of the SAME physical kernel,
with a derived analytic remainder. These coefficients may be subtracted
before applying Cauchy to a larger finite contour. -/
theorem actual_ordinary_pole_principal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    ∃ (m : ℕ) (h : ℂ→ℂ),
      AnalyticAt ℂ (fun k => (k-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k) a ∧
      AnalyticAt ℂ h a ∧ ∀ k : ℂ,k≠a →
        ActualFiniteSpectralContour.integrand p ell hell σ T X Y k=
          (∑ j∈Finset.range (m+1),
            (iteratedDeriv j (fun w => (w-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y w) a/
              (j.factorial:ℂ))/(k-a)^(m+1-j))+h k :=
  meromorphic_principal_part (actual_integrand_meromorphic p ell hell hσ T X Y ha)

/-- Actual ordinary finite-pole circles, BOTH parities/banks and every
finite source/observer/time. All analytic and integrability data are
derived. No assumption that a finite low spectral zero is simple. -/
theorem actual_ordinary_pole_circle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    ∃ (m : ℕ) (R : ℝ),0<R ∧
      AnalyticAt ℂ (fun k => (k-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k) a ∧
      ∀ r : ℝ,0<r → r<R →
        CircleIntegrable (ActualFiniteSpectralContour.integrand p ell hell σ T X Y) a r ∧
        (∮ k in C(a,r),ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)=
          (2*Real.pi*I)*(iteratedDeriv m
            (fun k => (k-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k) a /
            (m.factorial:ℂ)) :=
  meromorphic_circle (actual_integrand_meromorphic p ell hell hσ T X Y ha)

/-- The local integration circle can also be chosen entirely within
the SAME physical bank. This supplies the geometric interface for
subsequent deformation of an ordinary, non-cut pole hole. -/
theorem actual_ordinary_pole_circle_in_bank (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    ∃ (m : ℕ) (R : ℝ),0<R ∧
      AnalyticAt ℂ (fun k => (k-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k) a ∧
      ∀ r : ℝ,0<r → r<R →
        (∀ k∈closedBall a r,0<σ*k.re) ∧
        CircleIntegrable (ActualFiniteSpectralContour.integrand p ell hell σ T X Y) a r ∧
        (∮ k in C(a,r),ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)=
          (2*Real.pi*I)*(iteratedDeriv m
            (fun k => (k-a)^(m+1)*ActualFiniteSpectralContour.integrand p ell hell σ T X Y k) a /
            (m.factorial:ℂ)) := by
  obtain ⟨m,R,hR,hg,hc⟩ := actual_ordinary_pole_circle p ell hell hσ T X Y ha
  have hopen : IsOpen {k : ℂ | 0<σ*k.re} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ha)
  refine ⟨m,min R δ,lt_min hR hδ,hg,?_⟩
  intro r hr hrR
  exact ⟨fun k hk=>hδb (closedBall_subset_ball (hrR.trans_le (min_le_right R δ)) hk),
    hc r hr (hrR.trans_le (min_le_left R δ))⟩

end RWZ.SpectralContourPole
