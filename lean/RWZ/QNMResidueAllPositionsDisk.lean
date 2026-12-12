import RWZ.QNMResidueAllPositionsAlgebra

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def hattedTarget (s : ℂ) (X : ℝ) : RadialState :=
  if 0<X then (beta s,-beta s) else (QNMActualHorizon.incomingTarget s,QNMActualHorizon.incomingTarget s)

theorem weightedH_positive {X : ℝ} (hX : 0<X) (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    weightedH ell hell R s X=QNMActualHorizon.positiveWeighted ell hell R s X := by
  simp only [weightedH,QNMActualHorizon.positiveWeighted,abs_of_pos hX]

theorem weightedH_negative {X : ℝ} (hX : X<0) (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    weightedH ell hell R s X=QNMActualHorizon.negativeWeighted ell hell R s X := by
  simp only [weightedH,QNMActualHorizon.negativeWeighted,abs_of_neg hX,Complex.ofReal_neg,mul_neg,neg_mul]

theorem actual_weightedH_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ}
    (ha : 0<a) (hX : X≠0) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>weightedH ell hell R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀s : ℂ,‖s+(R:ℂ)‖≤a → ‖weightedH ell hell R s X-hattedTarget s X‖≤C/sqrt R := by
  by_cases hx : 0<X
  · simpa only [weightedH_positive hx,hattedTarget,if_pos hx,beta] using
      QNMActualHorizon.actual_positive_ready ell hell ha hx
  · have hx' : X<0 := lt_of_le_of_ne (le_of_not_gt hx) hX
    simpa only [weightedH_negative hx',hattedTarget,if_neg hx] using
      QNMActualHorizon.actual_negative_ready ell hell ha hx'

theorem beta_bounds {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) :
    2/PhysicalIncidenceN1.muBound a≤‖beta s‖ ∧ ‖(beta s)⁻¹‖≤PhysicalIncidenceN1.muBound a := by
  let F := PhysicalIncidenceN1.muBound a
  have hF : 0<F := Real.exp_pos _
  have hm := (PhysicalIncidenceN1.mu_norm_bounds hs).1
  have hmp : 0<‖PhysicalIncidenceN1.mu s‖ := norm_pos_iff.mpr (PhysicalIncidenceN1.mu_nonzero s)
  have he : ‖beta s‖=2/‖PhysicalIncidenceN1.mu s‖ := by
    rw [beta_dictionary,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one]
  have hl : 2/F≤‖beta s‖ := by
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) hmp hm
  refine ⟨hl,?_⟩
  exact inverse_bound hF ((show 1/F≤2/F by exact div_le_div_of_nonneg_right (by norm_num) hF.le).trans hl)

/-- ACTUAL Bhat is nonzero on the WHOLE high fixed disk, derived from
its actual beta-error. No nonvanishing or inverse estimate is assumed. -/
theorem actual_hatB_safe (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 : ℝ,0<R0 ∧ ∀R : ℝ,R0≤R →
      PhysicalIncidenceProjector.threshold .axial ell a≤R ∧
      ∀s : ℂ,‖s+(R:ℂ)‖≤a →
        1/PhysicalIncidenceN1.muBound a≤‖hatB ell hell R s‖ ∧
        hatB ell hell R s≠0 ∧ ‖(hatB ell hell R s)⁻¹‖≤PhysicalIncidenceN1.muBound a := by
  obtain ⟨Rb,CB,hRb,hCB,hb⟩ := actual_hatB_error ell hell ha
  let F := PhysicalIncidenceN1.muBound a
  have hF : 0<F := Real.exp_pos _
  refine ⟨max Rb (max (PhysicalIncidenceProjector.threshold .axial ell a) ((F*CB)^2)),
    lt_of_lt_of_le hRb (le_max_left _ _),?_⟩
  intro R hR
  have hRb' := (le_max_left _ _).trans hR
  have hP := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hsq : (F*CB)^2≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := lt_of_lt_of_le hRb hRb'
  have hsmall : CB/sqrt R≤1/F := by
    apply (div_le_div_iff₀ (sqrt_pos.mpr hRp) hF).mpr
    simpa only [one_mul,mul_comm] using Real.le_sqrt_of_sq_le hsq
  refine ⟨hP,?_⟩
  intro s hs
  have he : ‖hatB ell hell R s-beta s‖≤1/F :=
    (hb R hRb' s hs).trans hsmall
  have hbet := (beta_bounds hs).1
  have hd := norm_sub_norm_le (beta s) (hatB ell hell R s)
  rw [norm_sub_rev] at hd
  change 2/F≤‖beta s‖ at hbet
  have hl : 1/F≤‖hatB ell hell R s‖ := by
    linarith [show 2/F=1/F+1/F by ring]
  have hn : 0<‖hatB ell hell R s‖ := lt_of_lt_of_le (one_div_pos.mpr hF) hl
  exact ⟨hl,norm_pos_iff.mp hn,inverse_bound hF hl⟩

theorem hatted_target_bound {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) (X : ℝ) :
    ‖hattedTarget s X‖≤PhysicalIncidenceN1.hBound a := by
  have hm := (PhysicalIncidenceN1.model_bounds hs).1
  by_cases hx : 0<X
  · simp only [hattedTarget,if_pos hx,Prod.norm_def,norm_neg,max_self]
    exact (norm_snd_le (PhysicalIncidenceN1.hModel s)).trans hm
  · simp only [hattedTarget,if_neg hx,Prod.norm_def,max_self]
    exact (norm_fst_le (PhysicalIncidenceN1.hModel s)).trans hm

theorem target_dictionary (s : ℂ) (X : ℝ) : (beta s)⁻¹ • hattedTarget s X=target s X := by
  by_cases hx : 0<X
  · simp only [hattedTarget,target,if_pos hx,Prod.smul_mk,smul_eq_mul,mul_neg,inv_mul_cancel₀ (beta_nonzero s)]
  · simp only [hattedTarget,target,if_neg hx,Prod.smul_mk,smul_eq_mul,leftMode,div_eq_mul_inv]
    apply Prod.ext <;> dsimp only <;> ring

/-- Whole-fixed-disk normalization before evaluating at any root. The
family is the actual hatted state divided by the proved nonzero actual
Bhat; its analytic model is explicit. No radial/error hypothesis remains. -/
theorem actual_mode_disk_ready (ell : ℕ) (hell : 2≤ell) {a X : ℝ}
    (ha : 0<a) (hX : X≠0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>mode ell hell R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀s : ℂ,‖s+(R:ℂ)‖≤a → hatB ell hell R s≠0 ∧
        ‖mode ell hell R s X-target s X‖≤C/sqrt R := by
  obtain ⟨Rh,CH,hRh,hCH,hH⟩ := actual_weightedH_ready ell hell ha hX
  obtain ⟨Rb,CB,hRb,hCB,hB⟩ := actual_hatB_error ell hell ha
  obtain ⟨Rs,hRs,hsafe⟩ := actual_hatB_safe ell hell ha
  let F := PhysicalIncidenceN1.muBound a
  let T := PhysicalIncidenceN1.hBound a
  let C := F*CH+F^2*CB*T
  have hF : 0<F := Real.exp_pos _
  have hT : 0<T := by dsimp [T,PhysicalIncidenceN1.hBound,PhysicalIncidenceN1.muBound]; positivity
  refine ⟨max Rh (max Rb Rs),C,lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR
  have hRh' := (le_max_left _ _).trans hR
  have hRb' := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRs' := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  obtain ⟨hP,hS⟩ := hsafe R hRs'
  obtain ⟨hh,herr⟩ := hH R hRh'
  refine ⟨?_,?_⟩
  · intro s hs
    have hsn : ‖s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
    exact ((hatB_analytic_disk ell hell ha hP s hs).inv (hS s hsn).2.1).smul (hh s hs)
  · intro s hs
    have hb := hS s hs
    refine ⟨hb.2.1,?_⟩
    have he := vector_quotient_error hb.2.1 (beta_nonzero s) hF.le hb.2.2
      (beta_bounds hs).2 (herr s hs) (hB R hRb' s hs) (hatted_target_bound hs X)
    rw [target_dictionary] at he
    exact he.trans_eq (by dsimp [C]; ring)

end RWZ.QNMResidueAllPositions
