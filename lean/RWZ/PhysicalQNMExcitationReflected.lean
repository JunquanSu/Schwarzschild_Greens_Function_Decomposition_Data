import RWZ.PhysicalQNMExcitationUnit

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

noncomputable def oppositeCoordinates (ell : ℕ) (R : ℝ) (s : ℂ) : RadialState :=
  horizonPeriodLeadingInverse s (1/(R:ℂ)) (oppositeNormalized ell s (1/R))

/-- The actual reflected connection numerator, defined from its ordered
physical Wronskian, not by subtracting another part of the full kernel. -/
noncomputable def hatB (ell : ℕ) (hell : 2 ≤ ell) (R : ℝ) (s : ℂ) : ℂ :=
  RWZ.wronskian (opposite ell s (1/R)) (deriv (opposite ell s) (1/R))
    (PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s).1
    (PhysicalIncidenceProjector.hatState .axial ell hell R (1/R) s).2/(-2*s)

theorem inverse_determinant (s X : ℂ) (d h : RadialState) :
    horizonStateDet (horizonPeriodLeadingInverse s X d) (horizonPeriodLeadingInverse s X h) =
      (d.2*h.1-d.1*h.2)/2 := by
  rw [horizon_period_leading_inverse_apply,horizon_period_leading_inverse_apply]
  dsimp [horizonStateDet]
  linear_combination ((d.2*h.1-d.1*h.2)/2)*horizon_period_leading_exp_cancel s X

theorem hatB_determinant (ell : ℕ) (hell : 2 ≤ ell) (R : ℝ) {s : ℂ} (hs : s ≠ 0) :
    hatB ell hell R s = horizonStateDet (oppositeCoordinates ell R s)
      (PhysicalIncidenceN1.positiveCoordinates ell hell R s) := by
  unfold oppositeCoordinates PhysicalIncidenceN1.positiveCoordinates
  rw [inverse_determinant]
  simp only [hatB,oppositeNormalized,PhysicalIncidenceSmallTransport.normalizedHat,
    PhysicalIncidenceSmallTransport.normalize,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',ContinuousLinearMap.smul_apply,
    smul_eq_mul,Prod.fst,Prod.snd]
  unfold RWZ.wronskian
  field_simp [hs]
  ring

theorem opposite_coordinate_error (ell : ℕ) (hell : 2 ≤ ell) {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖oppositeCoordinates ell R s-((1,0):RadialState)‖ ≤
      (8*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/R := by
  have hQ : 0 ≤ potentialMass (physicalPotential .axial ell) := integral_nonneg fun x => abs_nonneg _
  have hsb : s ∈ closedBall (-(R:ℂ)) a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hsb
  have hRo := PhysicalIncidenceN1.real_cutoff ell ha hR
  have hu := opposite_unit_errors ell hell hd.2.2.1 (by linarith [hd.2.2.2.2]) (1/R)
  let E := Complex.exp (s*((1/R:ℝ):ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hphys : ‖oppositeNormalized ell s (1/R)-((E,E):RadialState)‖ ≤
      Real.exp 2*(4*potentialMass (physicalPotential .axial ell)/‖s‖) := by
    have hvalue : opposite ell s (1/R)-E = E*(opposite ell s (1/R)/E-1) := by field_simp [hE,hd.2.2.2.1]
    have hprime : deriv (opposite ell s) (1/R)/s-E =
        E*(deriv (opposite ell s) (1/R)/(s*E)-1) := by
      field_simp [hE,hd.2.2.2.1]
      ring
    have hEn : ‖E‖ ≤ Real.exp 2 := by
      simpa [E] using (horizon_period_leading_anchor_phase ha.le hRo hs).2
    change max ‖opposite ell s (1/R)-E‖ ‖deriv (opposite ell s) (1/R)/s-E‖ ≤ _
    rw [hvalue,hprime,norm_mul,norm_mul]
    exact max_le (mul_le_mul hEn hu.1 (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul hEn hu.2 (norm_nonneg _) (Real.exp_pos _).le)
  have hid : horizonPeriodLeadingInverse s (1/(R:ℂ)) ((E,E):RadialState) = (1,0) := by
    have he := congrArg (fun A : RadialState →L[ℂ] RadialState => A (1,0))
      (horizon_period_leading_inverse_left s (1/(R:ℂ)))
    simpa [horizon_period_leading_frame_apply,E] using he
  unfold oppositeCoordinates
  rw [←hid,←map_sub]
  have hb := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (PhysicalIncidenceN1.positive_frame_bounds ha.le hRo hs).2 hphys
      (norm_nonneg _) (Real.exp_pos _).le)
  have hn := (horizon_critical_outer_leg_disk ha.le hRo hs).2.1
  have hden : 0 < R/2 := by linarith [hd.1]
  have hmass := div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 4*potentialMass (physicalPotential .axial ell)) hden hn
  calc
    _ ≤ Real.exp 2*(Real.exp 2*(4*potentialMass (physicalPotential .axial ell)/(R/2))) :=
      hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le) (Real.exp_pos _).le)
    _ = _ := by ring

theorem actual_hatB_error (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
      ‖hatB ell hell R s-2*Complex.I/PhysicalIncidenceN1.mu s‖ ≤ C/Real.sqrt R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := PhysicalIncidenceN1.actual_positive_error ell hell ha
  let CD := 1+8*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell)
  let C := 2*(CD*(PhysicalIncidenceN1.hBound a+Ch)+Ch)
  have hQ : 0 ≤ potentialMass (physicalPotential .axial ell) := integral_nonneg fun x => abs_nonneg _
  have hCD : 0 < CD := by dsimp [CD]; positivity
  have hMH : 0 ≤ PhysicalIncidenceN1.hBound a := by
    dsimp [PhysicalIncidenceN1.hBound,PhysicalIncidenceN1.muBound]; positivity
  refine ⟨max Rh (max (PhysicalIncidenceProjector.threshold .axial ell a) 1),C,
    lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  have hrh : Rh ≤ R := (le_max_left _ _).trans hR
  have hrj : PhysicalIncidenceProjector.threshold .axial ell a ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hr1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hsq := PhysicalIncidenceN1.rate_control hr1
  have hD : ‖oppositeCoordinates ell R s-((1,0):RadialState)‖ ≤ CD*(1/Real.sqrt R) := by
    apply (opposite_coordinate_error ell hell ha hrj hs).trans
    calc
      _ ≤ CD/R := div_le_div_of_nonneg_right (by dsimp [CD]; linarith) (by linarith)
      _ = CD*(1/R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq.2.2.1 hCD.le
  have hH' : ‖PhysicalIncidenceN1.positiveCoordinates ell hell R s-PhysicalIncidenceN1.hModel s‖ ≤
      Ch*(1/Real.sqrt R) := by simpa only [div_eq_mul_inv,one_mul] using hH R hrh s hs
  have hb := PhysicalIncidenceN1.det_error (by positivity : 0 ≤ 1/Real.sqrt R)
    ((div_le_one hsq.1).mpr hsq.2.1) hCD.le hCh.le (by norm_num : (0:ℝ) ≤ 1)
    hD hH' (by norm_num [Prod.norm_def] : ‖((1,0):RadialState)‖ ≤ (1:ℝ))
    (PhysicalIncidenceN1.model_bounds hs).1
  have hs0 := (PhysicalIncidenceProjector.disk_domain .axial ell ha hrj
    (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs)).2.2.2.1
  rw [hatB_determinant ell hell R hs0]
  simpa [horizonStateDet,PhysicalIncidenceN1.hModel,C,div_eq_mul_inv] using hb

end RWZ.PhysicalQNMExcitation
