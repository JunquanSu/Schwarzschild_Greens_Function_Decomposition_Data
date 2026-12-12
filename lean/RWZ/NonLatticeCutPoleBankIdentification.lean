import RWZ.NonLatticeCutPoleBankWronskian
import RWZ.NegativeRadialBank

namespace RWZ.NonLatticeCutPole.Bank
open Set Filter Complex ExteriorJost
open NegativeRadialBank
open scoped Topology

noncomputable def valueRatio (ell : ℕ) (β : ℝ) (A σ t : ℝ) : ℂ :=
  outgoingJost .axial ell A σ (frequency β) t/
    pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)

theorem pullback_eventually_nonzero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠt in atTop,pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)≠0 := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  have h := (actual_ray_pullback_unit_rows hL hβ hA hσ).1.eventually_ne (by norm_num : (1:ℂ)≠0)
  filter_upwards [h] with t ht
  intro hz
  apply ht
  rw [hz,zero_div]

theorem actual_value_ratio_unit (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (valueRatio ell β A σ) atTop (𝓝 1) := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  have hn := (actual_ray_pullback_unit_rows hL hβ hA hσ).1
  have ho := (outgoing_actual_unit_rows ell hell hβ hA hσ).1
  have h := ho.div hn (by norm_num : (1:ℂ)≠0)
  simp only [div_self (show (1:ℂ)≠0 by norm_num)] at h
  apply h.congr'
  filter_upwards [pullback_eventually_nonzero ell hell hβ hA hσ] with t ht
  unfold valueRatio
  change (outgoingJost .axial ell A σ (frequency β) t/Complex.exp (nu β*exteriorRayPoint A 0 σ t))/
    (pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)/
      Complex.exp (nu β*exteriorRayPoint A 0 σ t))=_
  field_simp [ht]

theorem actual_both_bank_tail_rows (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃T : ℝ,∀t>T,
      outgoingJost .axial ell A σ (frequency β) t=
        pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t) ∧
      outgoingPrime .axial ell A σ (frequency β) t=
        pullbackFirst (multipoleL ell) β σ (exteriorRayPoint A 0 σ t) := by
  have hL : 0≤multipoleL ell := by linarith [multipole_L_bound ell hell]
  obtain ⟨Tw,hW⟩ := actual_comparison_wr_tail_zero ell hell hβ hA hσ
  obtain ⟨Tn,hNode⟩ := eventually_atTop.mp (pullback_eventually_nonzero ell hell hβ hA hσ)
  obtain ⟨Tr,hRad⟩ := eventually_atTop.mp ((actual_ray_rho_re_atBot hA hσ).eventually (eventually_lt_atBot (0:ℝ)))
  let T := max Tw (max Tn Tr)
  have hw (t : ℝ) (ht : T<t) : comparisonWr ell β A σ t=0 :=
    hW t ((le_max_left _ _).trans_lt ht)
  have hn (t : ℝ) (ht : T<t) : pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)≠0 :=
    hNode t (((le_max_left _ _).trans (le_max_right _ _)).trans ht.le)
  have hr (t : ℝ) (ht : T<t) : (rayRho A σ t).re<0 :=
    hRad t (((le_max_right _ _).trans (le_max_right _ _)).trans ht.le)
  have hd (t : ℝ) (ht : T<t) : HasDerivAt (valueRatio ell β A σ) 0 t := by
    have ho := outgoing_derivative .axial ell hell hA hσ (frequency_nonzero hβ) (frequency_damping β σ) t
    have hp := actual_ray_value_hasDeriv hL hβ hA (hr t ht)
    apply (ho.div hp (hn t ht)).congr_deriv
    have he : speed σ*outgoingPrime .axial ell A σ (frequency β) t*
        pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t)-
        outgoingJost .axial ell A σ (frequency β) t*
          (speed σ*pullbackFirst (multipoleL ell) β σ (exteriorRayPoint A 0 σ t))=
        speed σ*comparisonWr ell β A σ t := by unfold comparisonWr;ring
    rw [he,hw t ht,mul_zero,zero_div]
  have hRatio (t : ℝ) (ht : T<t) : valueRatio ell β A σ t=1 := by
    have hc (u : ℝ) (hu : T<u) : valueRatio ell β A σ u=valueRatio ell β A σ t :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun v hv=>(hd v hv).differentiableAt.differentiableWithinAt)
        (fun v hv=>(hd v hv).deriv) hu ht
    have hl : Tendsto (valueRatio ell β A σ) atTop (𝓝 (valueRatio ell β A σ t)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop T] with u hu
      exact (hc u hu).symm
    exact tendsto_nhds_unique hl (actual_value_ratio_unit ell hell hβ hA hσ)
  refine ⟨T,fun t ht=>?_⟩
  have hval : outgoingJost .axial ell A σ (frequency β) t=
      pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t) := by
    have h := (div_eq_iff (hn t ht)).mp (hRatio t ht)
    simpa only [one_mul] using h
  refine ⟨hval,?_⟩
  have h := hw t ht
  unfold comparisonWr at h
  rw [hval] at h
  exact mul_left_cancel₀ (hn t ht) (sub_eq_zero.mp h)

theorem actual_spatial_bank_tail_rows (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃T : ℝ,∀t>T,
      spatialJost .axial ell σ (frequency β) (exteriorRayPoint A 0 σ t)=
        pullbackValue (multipoleL ell) β σ (exteriorRayPoint A 0 σ t) ∧
      deriv (spatialJost .axial ell σ (frequency β)) (exteriorRayPoint A 0 σ t)=
        pullbackFirst (multipoleL ell) β σ (exteriorRayPoint A 0 σ t) := by
  obtain ⟨T,hT⟩ := actual_both_bank_tail_rows ell hell hβ hA hσ
  refine ⟨T,fun t ht=>?_⟩
  rw [spatial_jost_ray,(spatial_jost_derivative_ray .axial ell hell hA hσ
    (frequency_nonzero hβ) (frequency_damping β σ) t).deriv]
  exact hT t ht

end RWZ.NonLatticeCutPole.Bank
