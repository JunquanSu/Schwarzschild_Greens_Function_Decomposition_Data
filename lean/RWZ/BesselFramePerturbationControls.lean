import RWZ.BesselFramePerturbationFinite

/-! Actual zero/nonzero perturbation and hostile branch/Jacobian controls.
The saved CAS companion separately checks Bessel values and matrix ordering. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_frame_perturbation_control_zero_interaction (a t : ℝ) :
    besselFramePerturbationInteraction a (fun _ => 0) t = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [bessel_frame_perturbation_interaction_apply]
  simp

theorem bessel_frame_perturbation_control_zero_terms (a b : ℝ) (n : ℕ) (t : ℝ) :
    propagationTerm (fun u => besselFramePerturbationInteraction a (fun _ => 0) (b + u)) (n + 1) t = 0 := by
  simp [propagationTerm, bessel_frame_perturbation_control_zero_interaction]

theorem bessel_frame_perturbation_control_zero_coordinates (a b t : ℝ) :
    besselFramePerturbationCoordinates a b (fun _ => 0) t = ContinuousLinearMap.id ℂ BesselFramePerturbationState := by
  unfold besselFramePerturbationCoordinates propagationSeries
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact bessel_frame_perturbation_control_zero_terms a b m (t - b)

theorem bessel_frame_perturbation_control_zero_frame (a b t : ℝ) :
    besselFramePerturbationPropagator a b (fun _ => 0) t = besselFramePerturbationFrame (besselFramePerturbationPoint a t) := by
  simp [besselFramePerturbationPropagator, bessel_frame_perturbation_control_zero_coordinates]

theorem bessel_frame_perturbation_control_weight_factor_one : besselFramePerturbationWeightFactor 1 = 1 := by
  norm_num [besselFramePerturbationWeightFactor]

theorem bessel_frame_perturbation_control_no_origin {a : ℝ} (ha : 0 < a) (t : ℝ) :
    besselFramePerturbationPoint a t ≠ 0 := by
  have hn : 0 < ‖besselFramePerturbationPoint a t‖ := ha.trans_le (bessel_frame_perturbation_point_norm ha t).1
  exact norm_pos_iff.mp hn

theorem bessel_frame_perturbation_control_negative_crossing_wronskian :
    besselFramePerturbationColumn false (-1) * besselFramePerturbationFirst true (-1) -
      besselFramePerturbationFirst false (-1) * besselFramePerturbationColumn true (-1) = -2 :=
  bessel_frame_perturbation_actual_wronskian (by norm_num [Complex.mem_slitPlane_iff])

theorem bessel_frame_perturbation_control_wrong_regular_phase {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    (-besselFramePerturbationColumn false z) * besselFramePerturbationFirst true z -
      (-besselFramePerturbationFirst false z) * besselFramePerturbationColumn true z = 2 := by
  linear_combination -bessel_frame_perturbation_actual_wronskian hz

theorem bessel_frame_perturbation_control_rejects_missing_tangent :
    (Complex.I : ℂ) • besselFramePerturbationKick ≠ besselFramePerturbationKick := by
  intro hh
  have he := congrArg (fun A : BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState => (A (1, 0)).2) hh
  simp [bessel_frame_perturbation_kick_apply] at he
  have hi := congrArg Complex.im he
  norm_num at hi

theorem bessel_frame_perturbation_control_full_deck_determinant :
    (-1 : ℂ) * (-1) - (-2 * Complex.I) * 0 = 1 := by ring

theorem bessel_frame_perturbation_control_rejects_K_only_deck :
    (1 : ℂ) * (-1) - (-2 * Complex.I) * 0 ≠ 1 := by norm_num

theorem bessel_frame_perturbation_control_actual_nonzero_source :
    let v := besselFramePerturbationInverse (besselFramePerturbationPoint 1 0) (1, 0)
    HasDerivAt (fun u => (besselFramePerturbationPropagator 1 0 (fun _ => (1 / 4 : ℂ)) u v).2)
      (2 * Complex.I) 0 := by
  dsimp only
  let v := besselFramePerturbationInverse (besselFramePerturbationPoint 1 0) (1, 0)
  have hd : HasDerivAt
      (fun u => (besselFramePerturbationPropagator 1 0 (fun _ => (1 / 4 : ℂ)) u v).2)
      (Complex.I * (1 + 3 / (4 * besselFramePerturbationPoint 1 0 ^ 2) + 1 / 4) *
        (besselFramePerturbationPropagator 1 0 (fun _ => (1 / 4 : ℂ)) 0 v).1) 0 :=
    (bessel_frame_perturbation_actual_two_row_ode (by norm_num : (0 : ℝ) < 1) 0
      (continuous_const : Continuous (fun _ : ℝ => (1 / 4 : ℂ))) v 0).snd
  have hi : besselFramePerturbationPropagator 1 0 (fun _ => (1 / 4 : ℂ)) 0 v = (1, 0) := by
    rw [bessel_frame_perturbation_propagator_initial]
    exact bessel_frame_perturbation_inverse_right (bessel_frame_perturbation_point_reflected_slit (by norm_num) 0) _
  rw [hi] at hd
  convert hd using 1
  norm_num [besselFramePerturbationPoint, mul_comm]

#print axioms bessel_frame_perturbation_finite_exists
#print axioms bessel_frame_perturbation_lift_identity
#print axioms bessel_frame_perturbation_actual_two_row_ode
#print axioms bessel_frame_perturbation_window_both_columns
#print axioms bessel_frame_perturbation_collar_mass
#print axioms bessel_frame_perturbation_propagator_error
#print axioms bessel_frame_perturbation_control_actual_nonzero_source
#print axioms bessel_frame_perturbation_control_rejects_missing_tangent

end RWZ
