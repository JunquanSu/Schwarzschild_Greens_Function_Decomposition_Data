import RWZ.HorizonRegularizedLeadingCompanion

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def horizonRegularizedLeadingRatio (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) : ℂ :=
  -horizonRegularizedLeadingE s R/horizonRegularizedLeadingV2 ell hell R s

theorem horizon_regularized_leading_scalar_inverse {u : ℂ} {δ : ℝ}
    (hsmall : ‖u+1‖≤(1/2:ℝ)) (herr : ‖u+1‖≤δ) :
    u≠0 ∧ ‖u⁻¹‖≤2 ∧ ‖u⁻¹+1‖≤2*δ := by
  have hc : (u+1)+(-u)=1 := by ring
  have ht := norm_add_le (u+1) (-u)
  rw [hc,norm_one,norm_neg] at ht
  have hn : 0<‖u‖ := by linarith
  have hne := norm_pos_iff.mp hn
  have hi : ‖u⁻¹‖≤2 := by
    rw [norm_inv]
    rw [←one_div]
    apply (div_le_iff₀ hn).mpr
    linarith
  refine ⟨hne,hi,?_⟩
  have he : u⁻¹+1=u⁻¹*(u+1) := by rw [mul_add,inv_mul_cancel₀ hne]; ring
  rw [he,norm_mul]
  exact mul_le_mul hi herr (norm_nonneg _) (by norm_num)

/-- Quantitative inversion comes from the actual SECOND unit row.
Neither a companion product-norm lower bound nor a desired matching rate
is an assumption. -/
theorem horizon_regularized_leading_actual_inverse
    (ell : ℕ) (hell : 2≤ell) {a R : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : s∈closedBall (-(R:ℂ)) a) :
    horizonRegularizedLeadingV2 ell hell R s≠0 ∧
      ‖(horizonRegularizedLeadingV2 ell hell R s)⁻¹‖≤
        2*‖(horizonRegularizedLeadingE s R)⁻¹‖ ∧
      ‖horizonRegularizedLeadingRatio ell hell R s‖≤2 ∧
      ‖horizonRegularizedLeadingRatio ell hell R s-1‖≤16*horizonRegularizedLeadingMass ell/R := by
  let V := horizonRegularizedLeadingV2 ell hell R s
  let E := horizonRegularizedLeadingE s R
  have hE : E≠0 := horizon_regularized_leading_E_ne_zero s R
  have hsmall : ‖V/E+1‖≤(1/2:ℝ) :=
    (PhysicalIncidenceProjector.companion_unit_errors .axial ell hell ha hR hs).2
  have herr := horizon_regularized_leading_companion_error ell hell ha hR hs
  obtain ⟨hu,hi,he⟩ := horizon_regularized_leading_scalar_inverse hsmall herr
  have hV : V≠0 := by intro hz; simp [hz] at hu
  have hid : V⁻¹=E⁻¹*(V/E)⁻¹ := by field_simp [hE,hV]
  have hratio : horizonRegularizedLeadingRatio ell hell R s=-(V/E)⁻¹ := by
    dsimp only [horizonRegularizedLeadingRatio,V,E]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  refine ⟨hV,?_,?_,?_⟩
  · change ‖V⁻¹‖≤2*‖E⁻¹‖
    rw [hid,norm_mul]
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq (by ring)
  · rw [hratio,norm_neg]
    exact hi
  · rw [hratio,show -(V/E)⁻¹-1=-((V/E)⁻¹+1) by ring,norm_neg]
    exact he.trans_eq (by ring)

end RWZ
