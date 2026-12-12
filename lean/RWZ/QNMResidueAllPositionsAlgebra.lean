import RWZ.QNMResidueAllPositionsSource

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def beta (s : ℂ) : ℂ := QNMActualHorizon.outgoingTarget s
noncomputable def leftMode (s : ℂ) : ℂ := QNMActualHorizon.incomingTarget s/beta s
noncomputable def weightedH (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  Complex.exp (s*((|X|:ℝ):ℂ)) • QNMActualHorizon.normalizedState ell hell R s X
noncomputable def mode (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  (hatB ell hell R s)⁻¹ • weightedH ell hell R s X
noncomputable def target (s : ℂ) (X : ℝ) : RadialState :=
  if 0<X then (1,-1) else (leftMode s,leftMode s)

theorem beta_dictionary (s : ℂ) : beta s=2*Complex.I/PhysicalIncidenceN1.mu s := rfl

theorem beta_nonzero (s : ℂ) : beta s≠0 := by
  rw [beta_dictionary]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (PhysicalIncidenceN1.mu_nonzero s)

theorem left_mode_dictionary (s : ℂ) :
    leftMode s=(PhysicalIncidenceN1.mu s-(PhysicalIncidenceN1.mu s)⁻¹)/(2*Complex.I) := by
  unfold leftMode
  rw [beta_dictionary]
  change (1-(PhysicalIncidenceN1.mu s)⁻¹^2)/(2*Complex.I/PhysicalIncidenceN1.mu s)=_
  field_simp [PhysicalIncidenceN1.mu_nonzero s,Complex.I_ne_zero]
  ring

theorem inverse_bound {F : ℝ} {z : ℂ} (hF : 0<F) (hz : 1/F≤‖z‖) : ‖z⁻¹‖≤F := by
  have hn : 0<‖z‖ := lt_of_lt_of_le (one_div_pos.mpr hF) hz
  rw [norm_inv]
  simpa only [one_div] using (one_div_le hn hF).mpr hz

/-- Generic two-row quotient estimate. Actual consumers discharge every
bound from actual Hhat/hatB theorems; no desired estimate remains there. -/
theorem vector_quotient_error {B b : ℂ} {x t : RadialState} {F EH EB T : ℝ}
    (hB : B≠0) (hb : b≠0) (hF : 0≤F)
    (hBI : ‖B⁻¹‖≤F) (hbI : ‖b⁻¹‖≤F)
    (hx : ‖x-t‖≤EH) (hbb : ‖B-b‖≤EB) (ht : ‖t‖≤T) :
    ‖B⁻¹ • x-b⁻¹ • t‖≤F*EH+F^2*EB*T := by
  have hE : 0≤EB := (norm_nonneg _).trans hbb
  have hi : ‖B⁻¹-b⁻¹‖≤F^2*EB := by
    have he : B⁻¹-b⁻¹=B⁻¹*(b-B)*b⁻¹ := by field_simp [hB,hb]
    rw [he,norm_mul,norm_mul,norm_sub_rev b B]
    exact (mul_le_mul (mul_le_mul hBI hbb (norm_nonneg _) hF) hbI
      (norm_nonneg _) (mul_nonneg hF hE)).trans_eq (by ring)
  have ht0 : 0≤T := (norm_nonneg _).trans ht
  rw [show B⁻¹ • x-b⁻¹ • t=B⁻¹ • (x-t)+(B⁻¹-b⁻¹) • t by module]
  calc
    _ ≤ ‖B⁻¹ • (x-t)‖+‖(B⁻¹-b⁻¹) • t‖ := norm_add_le _ _
    _ ≤ F*EH+(F^2*EB)*T := by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul hBI hx (norm_nonneg _) hF)
        (mul_le_mul hi ht (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Actual normalized UP both rows at the pole, with the exact abs(X)
weight. This is not an assumed continuation/radial dictionary. -/
theorem selected_mode_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C)
    (hB : hatB ell hell (realCenter n) (sPole ell hell n)≠0) (X : ℝ) :
    mode ell hell (realCenter n) (sPole ell hell n) X=
      Complex.exp (sPole ell hell n*((|X|:ℝ):ℂ)) •
        (ContinuedUP.value .axial ell 1 (sPole ell hell n) X,
          ContinuedUP.first .axial ell 1 (sPole ell hell n) X/sPole ell hell n) := by
  unfold mode weightedH QNMActualHorizon.normalizedState QNMActualHorizon.state
  change (hatB ell hell (realCenter n) (sPole ell hell n))⁻¹ •
    (Complex.exp (sPole ell hell n*((|X|:ℝ):ℂ)) •
      ((H ell hell (realCenter n) X (sPole ell hell n)).1,
       (H ell hell (realCenter n) X (sPole ell hell n)).2/sPole ell hell n))=_
  rw [selected_hatted_connection ell hell n hf X]
  simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  apply Prod.ext <;> dsimp only
  <;> field_simp [hB,hf.frequency_nonzero]
  <;> ring

end RWZ.QNMResidueAllPositions
