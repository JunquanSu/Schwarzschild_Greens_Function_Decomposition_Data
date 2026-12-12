import RWZ.FrequencyContourMeromorphicPoles
import RWZ.RetardedInverseTimeActual

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex ExteriorJost FrequencyContourMeromorphic
open scoped Topology

/-- One actual bank family: the SAME physical UHP inverse above the real
k axis, and its frozen actual NIA analytic germ below. No matching datum
is supplied; the overlap with the actual ordinary kernel is proved. -/
noncomputable def bankKernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (X Y : ℝ) (s : ℂ) : ℂ :=
  if 0<s.re then RetardedInverseTime.rawKernel p ell X Y s
  else germGreen p ell hell σ s X Y

theorem tilted_of_left_strict {s : ℂ} {σ : ℝ} (hr : s.re≤0)
    (hd : s∈rayDampingDomain σ) :
    s∈ExteriorCollar.dampingDomain bankDerivativeTilt σ := by
  change 0<(ExteriorCollar.damping s bankDerivativeTilt σ).re
  have he : (ExteriorCollar.damping s bankDerivativeTilt σ).re =
      -s.re/8+(damping s σ).re := by
    simp [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,damping,speed,
      Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  change 0<(damping s σ).re at hd
  linarith

theorem germ_ordinary_on_tilt (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ}
    (ht : s∈ExteriorCollar.dampingDomain bankDerivativeTilt σ)
    (hs0 : s≠0) (hd : 0≤(damping s σ).re) (X Y : ℝ) :
    germGreen p ell hell σ s X Y=ContinuedUP.green p ell hell σ s X Y := by
  have hu (Z : ℝ) := bank_derivative_UP_overlap p ell hell hσ ht hs0 hd Z
  have hw : germW p ell hell σ s=ContinuedUP.fullW p ell hell σ s := by
    rw [ContinuedUP.fullW_at p ell hell σ s 0]
    unfold germW
    rw [hu 0]
    rfl
  unfold germGreen
  rw [hu (max X Y),hw,ContinuedUP.green_quotient]
  rfl

theorem bank_kernel_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hd : s∈rayDampingDomain σ) (X Y : ℝ) :
    bankKernel p ell hell σ X Y s=ContinuedUP.green p ell hell σ s X Y := by
  by_cases hr : 0<s.re
  · rw [bankKernel,if_pos hr,RetardedInverseTime.raw_kernel_actual p ell hell hr]
    exact (ContinuedUP.green_UHP_eq p ell hell hσ hr hd.le X Y).symm
  · rw [bankKernel,if_neg hr]
    exact germ_ordinary_on_tilt p ell hell hσ (tilted_of_left_strict (le_of_not_gt hr) hd)
      (ContinuedUP.strict_subset_closed σ hd).2 hd.le X Y

theorem bank_kernel_upper (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {s : ℂ} (hs : 0<s.re) (X Y : ℝ) :
    bankKernel p ell hell σ X Y s=upperPhysicalKernel p ell hell s hs X Y := by
  rw [bankKernel,if_pos hs]
  exact RetardedInverseTime.raw_kernel_actual p ell hell hs X Y

theorem bank_kernel_upper_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {s : ℂ} (hs : 0<s.re) (X Y : ℝ) :
    AnalyticAt ℂ (bankKernel p ell hell σ X Y) s := by
  have ha := GreenKernel.Volt.Hol.physical_quotient_analytic p ell hell X Y s hs
  apply ha.congr
  filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hs)] with t ht
  simp only [bankKernel,if_pos ht]
  rfl

theorem bank_kernel_strict_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hd : s∈rayDampingDomain σ)
    (hw : ContinuedUP.fullW p ell hell σ s≠0) (X Y : ℝ) :
    AnalyticAt ℂ (bankKernel p ell hell σ X Y) s := by
  have hn := (PhysicalIncidence.H_rows_strict_analytic p ell hell (min X Y) σ hd).1.mul
    (ContinuedUP.value_strict_analytic p ell hell hσ (max X Y) s hd)
  have ha : AnalyticAt ℂ (fun t => ContinuedUP.green p ell hell σ t X Y) s :=
    hn.div (PhysicalIncidence.fullW_strict_analytic p ell hell hσ s hd) hw
  apply ha.congr
  filter_upwards [(ray_damping_domain_open σ).mem_nhds hd] with t ht
  exact (bank_kernel_ordinary p ell hell hσ ht X Y).symm

theorem bank_kernel_cut (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0<ν) (X Y : ℝ) :
    bankKernel p ell hell σ X Y (-(ν:ℂ))=ContinuedUP.green p ell hell σ (-(ν:ℂ)) X Y := by
  rw [bankKernel,if_neg (by simpa using (show ¬0< -ν by linarith))]
  exact germ_ordinary_on_tilt p ell hell hσ (nia_tilt_domain hν σ)
    (by exact_mod_cast neg_ne_zero.mpr hν.ne') (by simp [damping,speed,Complex.mul_re]) X Y

theorem bank_kernel_cut_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0<ν)
    (hνr : ν∉possibleCutPoles p ell hell σ) (X Y : ℝ) :
    AnalyticAt ℂ (bankKernel p ell hell σ X Y) (-(ν:ℂ)) := by
  apply (actual_green_analytic_off_exclusions p ell hell hσ hν hνr X Y).congr
  have hr : (-(ν:ℂ)).re<0 := by simp; linarith
  filter_upwards [Complex.continuous_re.continuousAt.eventually (eventually_lt_nhds hr)] with t ht
  simp [bankKernel,not_lt_of_ge ht.le]

/-- Literal physical inverse-frequency integrand. dk is supplied by each
actual contour parameterization; no 1/(2pi) or i factor is hidden here. -/
noncomputable def integrand (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (T X Y : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(T:ℂ))*bankKernel p ell hell σ X Y (-I*k)

end RWZ.ActualFiniteSpectralContour
