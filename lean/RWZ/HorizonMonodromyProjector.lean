import RWZ.HorizonMonodromyNorm

/-! Two-dimensional projector algebra, kept separate from the actual
Floquet identification. Physical consumers must discharge the eigenstate
and determinant premises from constructed solutions. -/
namespace RWZ
open Complex

noncomputable def horizonStateDet (h j : RadialState) : ℂ := h.1*j.2-h.2*j.1

noncomputable def horizonStateCovector (j : RadialState) : RadialState →L[ℂ] ℂ :=
  j.2 • ContinuousLinearMap.fst ℂ ℂ ℂ-j.1 • ContinuousLinearMap.snd ℂ ℂ ℂ

noncomputable def horizonStateRankOne (h j : RadialState) : RadialState →L[ℂ] RadialState :=
  (horizonStateCovector j).smulRight h

theorem horizon_state_rank_one_apply (h j v : RadialState) :
    horizonStateRankOne h j v = horizonStateDet v j • h := by
  simp [horizonStateRankOne,horizonStateCovector,horizonStateDet]
  congr 1
  ring

theorem horizon_state_cramer (h j v : RadialState) (hd : horizonStateDet h j ≠ 0) :
    v = (horizonStateDet v j/horizonStateDet h j) • h+
      (horizonStateDet h v/horizonStateDet h j) • j := by
  simp only [horizonStateDet] at hd
  apply Prod.ext <;>
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul,horizonStateDet] <;>
    field_simp [hd] <;> ring

/-- A norm lower bound from the two actual coordinate test vectors. It is
valid for the project's max product norm and needs no Euclidean convention. -/
theorem horizon_state_rank_one_norm_lower (h j : RadialState) :
    ‖h‖*‖j‖ ≤ ‖horizonStateRankOne h j‖ := by
  have h1 := ContinuousLinearMap.le_opNorm (horizonStateRankOne h j) ((1:ℂ),0)
  have h2 := ContinuousLinearMap.le_opNorm (horizonStateRankOne h j) ((0:ℂ),1)
  rw [horizon_state_rank_one_apply] at h1 h2
  simp only [horizonStateDet,one_mul,zero_mul,sub_zero,zero_sub,norm_neg,norm_smul,
    Prod.norm_def,norm_one,norm_zero,max_self,zero_le_one,max_eq_left,one_mul,mul_one] at h1 h2
  norm_num at h1 h2
  simp only [Prod.norm_def]
  rcases le_total ‖j.1‖ ‖j.2‖ with hj|hj
  · rw [max_eq_right hj]
    simpa only [mul_comm] using h1
  · rw [max_eq_left hj]
    simpa only [mul_comm] using h2

theorem horizon_state_eigen_decomposition (P : RadialState →L[ℂ] RadialState)
    (h j v : RadialState) (lam mu : ℂ) (hd : horizonStateDet h j ≠ 0)
    (hH : P h = lam • h) (hJ : P j = mu • j) :
    P v = (horizonStateDet v j/horizonStateDet h j) • (lam • h)+
      (horizonStateDet h v/horizonStateDet h j) • (mu • j) := by
  calc
    _ = P ((horizonStateDet v j/horizonStateDet h j) • h+
        (horizonStateDet h v/horizonStateDet h j) • j) := congrArg P (horizon_state_cramer h j v hd)
    _ = _ := by rw [P.map_add,P.map_smul,P.map_smul,hH,hJ]

/-- Projector identity. The physical propagation operator is never defined
by this formula; the independently constructed operator must satisfy the
two eigenvector equations before this lemma may be used. -/
theorem horizon_state_projector_identity (P : RadialState →L[ℂ] RadialState)
    (h j : RadialState) (lam mu : ℂ) (hd : horizonStateDet h j ≠ 0) (hgap : lam-mu ≠ 0)
    (hH : P h = lam • h) (hJ : P j = mu • j) :
    (lam-mu)⁻¹ • (P-mu • ContinuousLinearMap.id ℂ RadialState) =
      (horizonStateDet h j)⁻¹ • horizonStateRankOne h j := by
  apply ContinuousLinearMap.ext
  intro v
  change (lam-mu)⁻¹ • (P v-mu • v) =
    (horizonStateDet h j)⁻¹ • horizonStateRankOne h j v
  let a := horizonStateDet v j/horizonStateDet h j
  let b := horizonStateDet h v/horizonStateDet h j
  have hv : v = a • h+b • j := horizon_state_cramer h j v hd
  have hPv : P v = a • (lam • h)+b • (mu • j) :=
    horizon_state_eigen_decomposition P h j v lam mu hd hH hJ
  have hr : (horizonStateDet h j)⁻¹ • horizonStateRankOne h j v = a • h := by
    rw [horizon_state_rank_one_apply,smul_smul]
    congr 1
    dsimp [a]
    rw [div_eq_mul_inv,mul_comm]
  rw [hr,hPv,hv]
  have halg (aa bb : ℂ) :
      (lam-mu)⁻¹ • (aa • (lam • h)+bb • (mu • j)-mu • (aa • h+bb • j)) = aa • h := by
    apply Prod.ext <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
        Prod.fst_add,Prod.snd_add,smul_eq_mul] <;>
      field_simp [hgap] <;> ring
  exact halg a b

/-- The projector controls the product of the two normalization-dependent
state norms. Nonzero determinant and spectral gap are explicit safeguards. -/
theorem horizon_state_projector_product (P : RadialState →L[ℂ] RadialState)
    (h j : RadialState) (lam mu : ℂ) (hd : horizonStateDet h j ≠ 0) (hgap : lam-mu ≠ 0)
    (hH : P h = lam • h) (hJ : P j = mu • j) :
    ‖h‖*‖j‖ ≤ ‖horizonStateDet h j‖*(‖P‖+‖mu‖)/‖lam-mu‖ := by
  have he := horizon_state_projector_identity P h j lam mu hd hgap hH hJ
  have hr : horizonStateRankOne h j =
      horizonStateDet h j • ((lam-mu)⁻¹ • (P-mu • ContinuousLinearMap.id ℂ RadialState)) := by
    rw [he,smul_smul,mul_inv_cancel₀ hd,one_smul]
  have hn : ‖P-mu • ContinuousLinearMap.id ℂ RadialState‖ ≤ ‖P‖+‖mu‖ := by
    calc
      _ ≤ ‖P‖+‖mu • ContinuousLinearMap.id ℂ RadialState‖ := norm_sub_le _ _
      _ = ‖P‖+‖mu‖*‖ContinuousLinearMap.id ℂ RadialState‖ :=
        congrArg (fun r : ℝ => ‖P‖+r) (_root_.norm_smul mu (ContinuousLinearMap.id ℂ RadialState))
      _ ≤ _ := add_le_add_left (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := RadialState)) (norm_nonneg mu)) _
  calc
    _ ≤ ‖horizonStateRankOne h j‖ := horizon_state_rank_one_norm_lower h j
    _ = ‖horizonStateDet h j‖*‖P-mu • ContinuousLinearMap.id ℂ RadialState‖/‖lam-mu‖ := by
      calc
        _ = ‖horizonStateDet h j‖*‖(lam-mu)⁻¹ • (P-mu • ContinuousLinearMap.id ℂ RadialState)‖ := by
          rw [hr]
          exact _root_.norm_smul (horizonStateDet h j) ((lam-mu)⁻¹ • (P-mu • ContinuousLinearMap.id ℂ RadialState))
        _ = ‖horizonStateDet h j‖*(‖(lam-mu)⁻¹‖*‖P-mu • ContinuousLinearMap.id ℂ RadialState‖) := by
          rw [_root_.norm_smul ((lam-mu)⁻¹) (P-mu • ContinuousLinearMap.id ℂ RadialState)]
        _ = _ := by rw [norm_inv]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) (norm_nonneg _)

end RWZ
