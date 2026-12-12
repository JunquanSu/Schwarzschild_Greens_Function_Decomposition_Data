import RWZ.ExteriorCriticalReturnFlow
import RWZ.CriticalCollarPotential

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

/-- All spatial geometry is FIXED as s varies over the whole disk. -/
theorem return_state_analytic (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) (δ t : ℝ) :
    AnalyticOnNhd ℂ (fun s => returnState ell a R B s δ t) (closedBall (-(R:ℂ)) a) := by
  have hh := (ExteriorCollar.collar_tilt_control ha hR).2.2.2.1
  have hd := ExteriorCollar.descent_parameter_holomorphic .axial ell hell hh
    (ExteriorCollar.collar_disk_admissible ha hR hB.le (Or.inl rfl)) (returnTime B δ t)
  have hf : DifferentiableOn ℂ (fun s => returnState ell a R B s δ t)
      (ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1) :=
    hd.differentiableOn.fst.prodMk hd.differentiableOn.snd.neg
  apply (hf.analyticOnNhd (ExteriorCollar.damping_domain_open _ _)).mono
  intro s hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hn)

theorem return_state_physical_bank (ell : ℕ) (hell : 2 ≤ ell)
    {a R B δ t : ℝ} {s : ℂ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) (hs : ‖s+(R:ℂ)‖ ≤ a)
    (hd : 0 ≤ (ExteriorJost.damping s 1).re) (hT : 0 ≤ returnTime B δ t) :
    returnState ell a R B s δ t =
      (ExteriorJost.spatialJost .axial ell 1 s (returnPoint (1/R) δ t),
       deriv (ExteriorJost.spatialJost .axial ell 1 s) (returnPoint (1/R) δ t)/s) := by
  obtain ⟨_,_,heta,hh,hh1⟩ := ExteriorCollar.collar_tilt_control ha hR
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hsd : s ∈ ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hs)
  have he := ExteriorCollar.descent_physical_closed_bank .axial ell hell hh hh1 hB
    heta (Or.inl rfl) hsd hs0 hd hT
  rw [ExteriorCollar.verticalState,return_point_dictionary] at he
  simp only [returnState,actualState,he]
  apply Prod.ext
  · rfl
  · dsimp only
    ring

/-- The full-leg bound is supplied by the SAME actual already constructed
descent state. No desired return error or terminal matching is a premise. -/
theorem return_state_uniform (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight Real.pi < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ) (s : ℂ) (δ t : ℝ),
      8*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a → 0 < δ → δ ≤ Real.pi →
      t ∈ Icc 0 (Real.pi-δ) → ‖returnState ell a R B s δ t‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := descent_subinterval_state_bound ell hell ha
    (lt_of_le_of_lt (le_max_left _ _) hB)
  refine ⟨M,hM,?_⟩
  intro R s δ t hR hs hδ hδπ ht
  have hT : 0 ≤ returnTime B δ t := by
    unfold returnTime
    linarith [le_max_right ExteriorCollar.farHeight Real.pi,ht.1]
  have hTB : returnTime B δ t ≤ B := by unfold returnTime; linarith [ht.2]
  simpa only [returnState,actualState,Prod.norm_def,norm_neg] using
    hb R s (returnTime B δ t) hR hs hT hTB

theorem return_disk_gap {R : ℝ} (hR : 1 ≤ R) :
    0 < 1/sqrt R ∧ 1/sqrt R ≤ Real.pi := by
  have hRp : 0 < R := by linarith
  have hs : 1 ≤ sqrt R := by simpa using sqrt_le_sqrt hR
  exact ⟨by positivity,(one_div_le_one_div_of_le (by norm_num) hs).trans
    (by linarith [Real.two_le_pi])⟩

theorem return_disk_actual_mass (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} {s : ℂ} (hR : 1 ≤ R) (haR : 2*a ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    (∫ t in (0:ℝ)..(Real.pi-1/sqrt R), ‖returnWeight ell (1/R) (1/sqrt R) s t‖) ≤
      2*exteriorCriticalReturnConstant ell/sqrt R := by
  have hRp : 0 < R := by linarith
  obtain ⟨hδ,hδπ⟩ := return_disk_gap hR
  have hm := return_weight_actual_integral ell hell (one_div_pos.mpr hRp) hδ hδπ s
  have hsn := critical_collar_frequency_lower haR hs
  have hprod : sqrt R/2 ≤ ‖s‖*(1/sqrt R) := by
    have ht := mul_le_mul_of_nonneg_right hsn (show 0 ≤ 1/sqrt R by positivity)
    have he : (R/2)*(1/sqrt R) = sqrt R/2 := by
      field_simp
      nlinarith only [sq_sqrt hRp.le]
    rwa [he] at ht
  exact hm.trans ((div_le_div_of_nonneg_left
    (exterior_critical_return_constant_positive ell).le (by positivity : 0 < sqrt R/2)
    hprod).trans_eq (by ring))

end RWZ.ExteriorCriticalReturn
