import RWZ.NonLatticeCutPoleBankUnits
import RWZ.NegativeRadialBank

namespace RWZ.NonLatticeCutPole.Bank
open Set Filter Complex ExteriorJost
open NegativeRadialBank
open scoped Topology

noncomputable def nu (β : ℝ) : ℂ := (β:ℂ)/2
noncomputable def frequency (β : ℝ) : ℂ := -nu β

theorem nu_nonzero {β : ℝ} (hβ : 0<β) : nu β≠0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne') (by norm_num)

theorem frequency_nonzero {β : ℝ} (hβ : 0<β) : frequency β≠0 := neg_ne_zero.mpr (nu_nonzero hβ)

theorem frequency_damping (β : ℝ) (σ : ℝ) : 0≤(damping (frequency β) σ).re := by
  simp [frequency,nu,damping,speed,Complex.mul_re,Complex.div_re,Complex.div_im]

noncomputable def comparisonWr (ell : ℕ) (β : ℝ) (A σ t : ℝ) : ℂ :=
  pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)*outgoingPrime .axial ell A σ (frequency β) t-
  outgoingJost .axial ell A σ (frequency β) t*pullbackFirst (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)

theorem comparison_wr_hasDeriv (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (hr : (rayRho A σ t).re<0) :
    HasDerivAt (comparisonWr ell β A σ) 0 t := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  have hv := actual_ray_value_hasDeriv hL hβ hA hr
  have hf := actual_ray_first_hasDeriv hL hβ hA hr
  have ho := outgoing_derivative .axial ell hell hA hσ (frequency_nonzero hβ) (frequency_damping β σ) t
  have hp := outgoing_prime_derivative .axial ell hell hA hσ (frequency_nonzero hβ) (frequency_damping β σ) t
  have hd := (hv.mul hp).sub (ho.mul hf)
  apply hd.congr_deriv
  unfold exteriorPotential exteriorRadialQ frequency nu rayRho
  simp only [neg_sq]
  ring

theorem outgoing_actual_unit_rows (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ=>outgoingJost .axial ell A σ (frequency β) t/
      Complex.exp (nu β*exteriorRayPoint A 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ=>outgoingPrime .axial ell A σ (frequency β) t/
      Complex.exp (nu β*exteriorRayPoint A 0 σ t)) atTop (𝓝 (nu β)) := by
  have hu := outgoing_unit_rows .axial ell hell hA hσ (frequency_nonzero hβ) (frequency_damping β σ)
  constructor
  · simpa only [frequency,neg_neg] using hu.1
  · have h := hu.2.const_mul (nu β)
    simp only [mul_one] at h
    apply h.congr'
    exact Eventually.of_forall (fun t=>by
      simp only [frequency,neg_neg]
      field_simp [nu_nonzero hβ]
      ring)

theorem actual_wave_norm (β : ℝ) (A σ t : ℝ) :
    ‖Complex.exp (nu β*exteriorRayPoint A 0 σ t)‖=Real.exp (β/2*A) := by
  rw [Complex.norm_exp]
  congr 1
  simp [nu,Complex.mul_re,Complex.div_re,Complex.div_im,exterior_ray_re]

theorem comparison_wr_scaled_zero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ=>comparisonWr ell β A σ t/
      (Complex.exp (nu β*exteriorRayPoint A 0 σ t))^2) atTop (𝓝 0) := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  have hn := actual_ray_pullback_unit_rows hL hβ hA hσ
  have ho := outgoing_actual_unit_rows ell hell hβ hA hσ
  have h := (hn.1.mul ho.2).sub (ho.1.mul hn.2)
  simp only [nu,one_mul,sub_self] at h
  apply h.congr'
  exact Eventually.of_forall (fun t=>by
    unfold comparisonWr nu
    simp only [div_eq_mul_inv,inv_pow]
    ring)

theorem comparison_wr_zero_limit (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (comparisonWr ell β A σ) atTop (𝓝 0) := by
  have h := ((comparison_wr_scaled_zero ell hell hβ hA hσ).norm).mul_const
    ((Real.exp (β/2*A))^2)
  simp only [norm_zero,zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply h.congr'
  exact Eventually.of_forall (fun t=>by
    change ‖comparisonWr ell β A σ t/(Complex.exp (nu β*exteriorRayPoint A 0 σ t))^2‖*
      (Real.exp (β/2*A))^2=‖comparisonWr ell β A σ t‖
    rw [norm_div,norm_pow,actual_wave_norm]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (Real.exp_ne_zero _)))

theorem actual_comparison_wr_tail_zero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃T : ℝ,∀t>T,comparisonWr ell β A σ t=0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((actual_ray_rho_re_atBot hA hσ).eventually (eventually_lt_atBot (0:ℝ)))
  have hd (t : ℝ) (ht : T<t) : HasDerivAt (comparisonWr ell β A σ) 0 t :=
    comparison_wr_hasDeriv ell hell hβ hA hσ (hT t ht.le)
  refine ⟨T,fun t ht=>?_⟩
  have hc (u : ℝ) (hu : T<u) : comparisonWr ell β A σ u=comparisonWr ell β A σ t :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv=>(hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv=>(hd v hv).deriv) hu ht
  have hl : Tendsto (comparisonWr ell β A σ) atTop (𝓝 (comparisonWr ell β A σ t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop T] with u hu
    exact (hc u hu).symm
  exact tendsto_nhds_unique hl (comparison_wr_zero_limit ell hell hβ hA hσ)

end RWZ.NonLatticeCutPole.Bank
