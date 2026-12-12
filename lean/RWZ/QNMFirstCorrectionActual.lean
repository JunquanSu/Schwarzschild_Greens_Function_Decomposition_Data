import RWZ.QNMFirstCorrectionFlow
import RWZ.QNMFirstCorrectionCanonical

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

/-- Coordinates of the SAME existing collar family. Its physical UP
dictionary is used only with the frozen admissible B/bank conditions. -/
noncomputable def actualCoordinates (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  besselFramePerturbationInverse (affineBesselPoint s R t) (transferState ell a R B s t)

theorem actual_coordinates_constructor (ell : ℕ) (hell : 2≤ell)
    {a R B δ t : ℝ} {s : ℂ} (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1)
    (ht : t∈window δ R) :
    actualCoordinates ell a R B s t=
      longCoordinates s R δ (criticalCollarCoefficient ell s R) t
        (actualInitialCoordinates ell a R B δ s) := by
  unfold actualCoordinates
  rw [←actual_constructor_eq ell hell ha hR hs hδ hδa ht]
  unfold actualConstructor besselAffineFramePropagator
  rw [affine_frame_point_dictionary]
  have hstrip := long_path_strip ha hR hs hδ hδa t ht
  have hslit : -affineBesselPoint s R t∈Complex.slitPlane := by
    rw [←affine_frame_point_dictionary]
    exact bessel_affine_frame_strip_reflected_slit hstrip
  rw [ContinuousLinearMap.comp_apply,bessel_frame_perturbation_inverse_left hslit]
  rfl

/-- Existing collar state, not an assigned perturbed column.
This is the first variation with the ACTUAL finite q; evaluation of its
first-profile integral as the Stokes coefficient is a later obligation. -/
theorem collar_family_first_variation (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → ∀s : ℂ,‖s+(R:ℂ)‖≤a → ∀B : ℝ,∀t∈window δ R,
        ‖actualCoordinates ell a R B s t-actualInitialCoordinates ell a R B δ s-
          firstActualIntegral ell s R δ t (actualInitialCoordinates ell a R B δ s)‖≤
            (C/R)*‖actualInitialCoordinates ell a R B δ s‖ := by
  obtain ⟨δ,Rq,C,hδ,hδ1,hδa,hRq,hC,hq⟩ := actual_ordered_first_variation ell hell ha
  refine ⟨δ,max Rq (besselAffineFrameDiskCutoff a),C,hδ,hδ1,
    hRq.trans_le (le_max_left _ _),hC,?_⟩
  intro R hR s hs B t ht
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hop := hq R hRqR s hs t ht
  let v := actualInitialCoordinates ell a R B δ s
  have hvec := ((longCoordinates s R δ (criticalCollarCoefficient ell s R) t-
    ContinuousLinearMap.id ℂ BesselFramePerturbationState-firstActualIntegral ell s R δ t).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
  rw [actual_coordinates_constructor ell hell ha hRg hs hδ.le hδa ht]
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,v] using hvec

end RWZ.QNMFirstCorrection
