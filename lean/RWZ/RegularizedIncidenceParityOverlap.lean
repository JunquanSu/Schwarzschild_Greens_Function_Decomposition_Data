import RWZ.RegularizedIncidenceQuadrant
import RWZ.DarbouxKernel
import RWZ.ExteriorParityStrength

namespace RWZ.RegularizedIncidenceParity
open Set Filter Metric Complex Real ExteriorJost GreenKernel
open scoped Topology

/-- Genuine actual UHP overlap of the frozen ordinary normalized
Darboux theorem. Its historical mass cutoff is used only on this open
overlap, not postulated as a continued-bank identity or final cutoff. -/
theorem actual_W_UHP_overlap (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : 0 < s.re)
    (hd : 0 < (damping s σ).re) (hlarge : multipoleL ell-3/2 < ‖s‖) :
    ContinuedUP.fullW .polar ell hell σ s=ContinuedUP.fullW .axial ell hell σ s := by
  have hs0 : s ≠ 0 := (positive_parameter_nonresonant s hs).1
  have hp : (darbouxGamma (multipoleL ell):ℂ)-s ≠ 0 := exterior_parity_strict_factor hd _
  have he := (physical_constructed_kernel_parity (multipole_L_bound ell hell)
    s hs hlarge hp 0 0).1
  rw [ContinuedUP.fullW_closed_eq .polar ell hell hσ hs.le hs0 hd.le,
    ContinuedUP.fullW_closed_eq .axial ell hell hσ hs.le hs0 hd.le]
  exact he

/-- Analytic continuation of the SAME actual Wronskians on a strict
bank. The only input equality is proved on an open UHP mass-clear patch. -/
theorem actual_W_strict_parity (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    ContinuedUP.fullW .polar ell hell σ s=ContinuedUP.fullW .axial ell hell σ s := by
  let A := multipoleL ell+darbouxGamma (multipoleL ell)+2
  let a : ℂ := (A:ℂ)-speed σ
  have hL := multipole_L_bound ell hell
  have hγ := exterior_parity_gamma_positive ell hell
  have ha : a ∈ rayDampingDomain σ := by
    rcases hσ with rfl|rfl <;> norm_num [a,rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im]
  have har : 0 < a.re := by simp only [a,speed,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]; dsimp [A]; linarith
  have ham : multipoleL ell-3/2 < ‖a‖ := by
    have hb := Complex.re_le_norm a
    have hr : a.re=A := by simp [a,speed,Complex.mul_re]
    rw [hr] at hb
    dsimp [A] at hb
    linarith
  have he := (PhysicalIncidence.fullW_strict_analytic .polar ell hell hσ).eqOn_of_preconnected_of_eventuallyEq
    (PhysicalIncidence.fullW_strict_analytic .axial ell hell hσ)
    (exterior_parity_domain_preconnected σ) ha
  apply he _ hd
  filter_upwards [(ray_damping_domain_open σ).mem_nhds ha,
    Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds har),
    continuous_norm.continuousAt.eventually (eventually_gt_nhds ham)] with t ht htr htm
  exact actual_W_UHP_overlap ell hell hσ htr ht htm

/-- Ordinary incidence equality for both genuine strict banks. No full-W
nonvanishing, parity conclusion or AS division is a premise. -/
theorem actual_Ainc_strict_parity (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hd : s ∈ rayDampingDomain σ) :
    PhysicalIncidence.Ainc .polar ell hell σ s=PhysicalIncidence.Ainc .axial ell hell σ s := by
  unfold PhysicalIncidence.Ainc
  rw [actual_W_strict_parity ell hell hσ hd]

end RWZ.RegularizedIncidenceParity
