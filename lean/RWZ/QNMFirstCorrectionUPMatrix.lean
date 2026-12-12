import RWZ.QNMFirstCorrectionCritical

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

theorem first_matrix_seed_exact (ell : ℕ) :
    firstMatrix ell (2*I,-1)=(2*(alpha ell:ℂ),2*I*(alpha ell:ℂ)) := by
  simp only [firstMatrix,regularMatrix,ContinuousLinearMap.smul_apply,matrix_apply,
    Prod.smul_mk,smul_eq_mul,Prod.fst,Prod.snd]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp [I_sq] <;> ring

theorem first_matrix_seed_nonzero (ell : ℕ) (hell : 2≤ell) :
    firstMatrix ell (2*I,-1)≠0 := by
  rw [first_matrix_seed_exact]
  intro he
  have hr := congrArg (fun v : BesselFramePerturbationState=>v.1.re) he
  norm_num at hr
  have hn := alpha_negative ell hell
  linarith

/-- First matrix acts on the LITERAL actual seed of the SAME canonical
UP family. Both q and seed bounds are internally discharged. This is
whole-disk analytic-family control; the genuine physical-bank dictionary
retains its damping guard in physical_state_bank_dictionary. -/
theorem actual_UP_first_matrix (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → ∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖actualCoordinates ell a R farHeight s (δ*R)-
        actualInitialCoordinates ell a R farHeight δ s-
        ((1/(sqrt R:ℂ)) • firstMatrix ell)
          (actualInitialCoordinates ell a R farHeight δ s)‖≤C/R := by
  obtain ⟨δ,Rq,Cq,hδ,hδ1,hδa,hRq,hCq,hq⟩ := actual_critical_first_operator ell hell ha.le
  obtain ⟨M,hM,hm⟩ := actual_seed_uniform ell hell ha
  refine ⟨δ,max Rq (besselAffineFrameDiskCutoff a),Cq*M,hδ,hδ1,hδa,
    hRq.trans_le (le_max_left _ _),mul_pos hCq hM,?_⟩
  intro R hR s hs
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_right _ _).trans hR
  have hRp : 0<R := hRq.trans_le hRqR
  have ht : δ*R∈window δ R := ⟨by nlinarith only [hδ,hRp],le_refl _⟩
  let v := actualInitialCoordinates ell a R farHeight δ s
  have hv : ‖v‖≤M := hm R δ s hRg hs hδ hδ1 hδa
  have hop := hq R hRqR s hs
  have he := ((longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R)-
    ContinuousLinearMap.id ℂ BesselFramePerturbationState-(1/(sqrt R:ℂ)) • firstMatrix ell).le_opNorm v).trans
    (mul_le_mul hop hv (norm_nonneg _) (div_nonneg hCq.le hRp.le))
  rw [actual_coordinates_constructor ell hell ha.le hRg hs hδ.le hδa ht]
  have hid : (Cq/R)*M=(Cq*M)/R := by ring
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,v,hid] using he

end RWZ.QNMFirstCorrection
