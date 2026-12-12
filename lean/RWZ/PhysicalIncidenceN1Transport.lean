import RWZ.PhysicalIncidenceN1Geometry
import RWZ.HorizonRegularizedLeading

namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology

/-- Exact REAL free transport in the global wave frame. -/
theorem free_frame_shift (s X : ℂ) (t : ℝ) :
    (PhysicalIncidenceSmallTransport.free s t).comp (horizonPeriodLeadingFrame s X) =
      horizonPeriodLeadingFrame s (X+(t:ℂ)) := by
  have he1 : Complex.exp (s*(X+(t:ℂ))) = Complex.exp (s*X)*Complex.exp (s*(t:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-s*(X+(t:ℂ))) = Complex.exp (-s*X)*Complex.exp (-s*(t:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,PhysicalIncidenceSmallTransport.free,
    horizon_period_leading_free_apply,PhysicalIncidenceSmallTransport.rotate_parameter,
    horizon_period_leading_frame_apply,he1,he2]
  apply Prod.ext <;> dsimp only <;> ring

theorem inverse_free_shift (s X : ℂ) (t : ℝ) :
    (horizonPeriodLeadingInverse s (X+(t:ℂ))).comp (PhysicalIncidenceSmallTransport.free s t) =
      horizonPeriodLeadingInverse s X := by
  have hf : PhysicalIncidenceSmallTransport.free s t =
      (horizonPeriodLeadingFrame s (X+(t:ℂ))).comp (horizonPeriodLeadingInverse s X) := by
    rw [←free_frame_shift,ContinuousLinearMap.comp_assoc,horizon_period_leading_inverse_right,
      ContinuousLinearMap.comp_id]
  rw [hf,←ContinuousLinearMap.comp_assoc,horizon_period_leading_inverse_left,
    ContinuousLinearMap.id_comp]

theorem positive_frame_bounds {a R : ℝ} {s : ℂ} (ha : 0 ≤ a)
    (hR : 2*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖horizonPeriodLeadingFrame s (1/(R:ℂ))‖ ≤ 2*Real.exp 2 ∧
    ‖horizonPeriodLeadingInverse s (1/(R:ℂ))‖ ≤ Real.exp 2 := by
  have hp := horizon_period_leading_anchor_phase ha hR hs
  apply horizon_period_leading_frame_norm (Real.exp_pos _).le
  · convert hp.2 using 1
    congr 2
    ring
  · convert hp.1 using 1
    congr 2
    ring

noncomputable def positiveCoordinates (ell : ℕ) (hell : 2 ≤ ell) (R : ℝ) (s : ℂ) : RadialState :=
  horizonPeriodLeadingInverse s (1/(R:ℂ))
    (PhysicalIncidenceSmallTransport.normalizedHat .axial ell hell R (1/R) s)

theorem free_coordinates (ell : ℕ) (hell : 2 ≤ ell) {R : ℝ} (hR : 0 < R) (s : ℂ) :
    horizonPeriodLeadingInverse s (1/(R:ℂ))
      (PhysicalIncidenceSmallTransport.exponential s (2/R)
        (PhysicalIncidenceProjector.hatAt .axial ell hell R s)) =
      horizonRegularizedLeadingCoordinates ell hell R s := by
  rw [←PhysicalIncidenceSmallTransport.free_eq_exponential s (show 0 ≤ 2/R by positivity)]
  have hX : -(1/(R:ℂ))+((2/R:ℝ):ℂ) = 1/(R:ℂ) := by push_cast; ring
  rw [←hX,←ContinuousLinearMap.comp_apply,inverse_free_shift]
  rfl

theorem target_dictionary (s : ℂ) : horizonRegularizedLeadingTarget s = hModel s := by
  simp [horizonRegularizedLeadingTarget,hModel,mu,horizon_period_leading_floquet_dictionary,div_eq_mul_inv]

/-- Actual HRL and actual finite real transport, with all desired state
error premises discharged. The closed frequency disk includes the lattice. -/
theorem actual_positive_error (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
      ‖positiveCoordinates ell hell R s-hModel s‖ ≤ C/Real.sqrt R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := horizon_regularized_leading_actual_error ell hell ha
  obtain ⟨Ct,hCt,hT⟩ := PhysicalIncidenceSmallTransport.physical_projector_error .axial ell hell
  let K := 2*Real.exp 2*(Ch+hBound a)
  let C := Real.exp 2*Ct*K+Ch
  let R0 := max Rh (max (PhysicalIncidenceProjector.threshold .axial ell a) 1)
  have hM : 0 ≤ hBound a := by dsimp [hBound,muBound]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨R0,C,lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  have hRh' : Rh ≤ R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell a ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hp : 0 < R := by linarith
  have hRo := real_cutoff ell ha hRj
  have herr := hH R hRh' s hs
  rw [target_dictionary] at herr
  have hnorm : ‖horizonRegularizedLeadingCoordinates ell hell R s‖ ≤ Ch+hBound a := by
    have hh := norm_add_le (horizonRegularizedLeadingCoordinates ell hell R s-hModel s) (hModel s)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add herr (model_bounds hs).1).trans
      (add_le_add_right (div_le_self hCh.le (rate_control hR1).2.1) _))
  have hseed : ‖PhysicalIncidenceProjector.hatAt .axial ell hell R s‖ ≤ K := by
    have hid := congrArg (fun A : RadialState →L[ℂ] RadialState =>
      A (PhysicalIncidenceProjector.hatAt .axial ell hell R s))
      (horizon_period_leading_inverse_right s (-(1/(R:ℂ))))
    have hn := (ContinuousLinearMap.le_opNorm (horizonPeriodLeadingFrame s (-(1/(R:ℂ))))
      (horizonRegularizedLeadingCoordinates ell hell R s)).trans
      (mul_le_mul (horizon_period_leading_anchor_conditioning ha.le hRo hs).1 hnorm
        (norm_nonneg _) (by positivity))
    change ‖horizonPeriodLeadingFrame s (-(1/(R:ℂ)))
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ))) (PhysicalIncidenceProjector.hatAt .axial ell hell R s))‖ ≤ K at hn
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hid
    rwa [hid] at hn
  have hdiff : ‖positiveCoordinates ell hell R s-horizonRegularizedLeadingCoordinates ell hell R s‖ ≤
      (Real.exp 2*Ct*K)/Real.sqrt R := by
    rw [←free_coordinates ell hell hp s]
    change ‖horizonPeriodLeadingInverse s (1/(R:ℂ))
      (PhysicalIncidenceSmallTransport.normalizedHat .axial ell hell R (1/R) s)-
      horizonPeriodLeadingInverse s (1/(R:ℂ))
      (PhysicalIncidenceSmallTransport.exponential s (2/R) (PhysicalIncidenceProjector.hatAt .axial ell hell R s))‖ ≤ _
    rw [←map_sub]
    have hb := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (positive_frame_bounds ha.le hRo hs).2 (hT a R s ha hRj hs)
        (norm_nonneg _) (Real.exp_pos _).le)
    calc
      _ ≤ Real.exp 2*((Ct/R^2)*K) := hb.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hseed (by positivity)) (Real.exp_pos _).le)
      _ = (Real.exp 2*Ct*K)*(1/R^2) := by ring
      _ ≤ (Real.exp 2*Ct*K)*(1/Real.sqrt R) :=
        mul_le_mul_of_nonneg_left (rate_control hR1).2.2.2 (by positivity)
      _ = _ := by ring
  have ht := (norm_sub_le_norm_sub_add_norm_sub (positiveCoordinates ell hell R s)
    (horizonRegularizedLeadingCoordinates ell hell R s) (hModel s)).trans (add_le_add hdiff herr)
  exact ht.trans_eq (by dsimp [C]; ring)

end RWZ.PhysicalIncidenceN1
