import RWZ.QNMFirstCorrectionOperatorBounds
import RWZ.QNMFirstCorrectionSeed

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

/-- ACTUAL normalized UP coordinate first correction. The seed is proved
to be (2i,-1)+O(1/R), not assumed. Actual BOTH-row selection is retained. -/
theorem actual_UP_coordinates_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖actualCoordinates ell a R farHeight s (δ*R)-((2*I,-1):RadialState)-
        ((1/(sqrt R:ℂ)) • firstMatrix ell) ((2*I,-1):RadialState)‖≤C/R := by
  obtain ⟨δ,Rm,Cm,hδ,hδ1,hδa,hRm,hCm,hm⟩ := actual_UP_first_matrix ell hell ha
  obtain ⟨Rs,Cs,hRs,hCs,hsd⟩ := actual_seed_model_error ell hell ha hδ hδ1 hδa
  let M := 1+‖firstMatrix ell‖
  have hM : 0<M := by dsimp [M];positivity
  refine ⟨δ,max Rm (max Rs 1),Cm+M*Cs,hδ,hδ1,hδa,hRm.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRmR : Rm≤R := (le_max_left _ _).trans hR
  have hRsR : Rs≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := zero_lt_one.trans_le hR1
  let c0 : RadialState := (2*I,-1)
  let v := actualInitialCoordinates ell a R farHeight δ s
  let E := (1/(sqrt R:ℂ)) • firstMatrix ell
  let A := ContinuousLinearMap.id ℂ RadialState+E
  have hseed : ‖v-c0‖≤Cs/R := hsd R hRsR s hs
  have hA : ‖A‖≤M := first_operator_bound (firstMatrix ell) hR1
  have he := (A.le_opNorm (v-c0)).trans
    (mul_le_mul hA hseed (norm_nonneg _) hM.le)
  have hfirst : ‖actualCoordinates ell a R farHeight s (δ*R)-v-E v‖≤Cm/R := hm R hRmR s hs
  have hid : actualCoordinates ell a R farHeight s (δ*R)-c0-E c0=
      (actualCoordinates ell a R farHeight s (δ*R)-v-E v)+A (v-c0) := by
    simp only [A,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply]
    abel
  change ‖actualCoordinates ell a R farHeight s (δ*R)-c0-E c0‖≤_
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hfirst he).trans_eq (by ring))

end RWZ.QNMFirstCorrection
