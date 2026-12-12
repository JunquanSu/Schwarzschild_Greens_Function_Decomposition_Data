import RWZ.QNMFirstCorrectionMatrices

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

noncomputable def passiveDown (square : Bool) (T : ℝ) : ℂ :=
  -I*(∫y in (-T)..T,passiveKernel square (1+(y:ℂ)*I))
noncomputable def finiteBesselOperator (ell : ℕ) (T : ℝ) :=
  stokesScalar ell • (shiftedDown T • regularMatrix+
    passiveDown false T • crossMatrix+passiveDown true T • recessiveMatrix)

theorem passive_down_bound (square : Bool) {T : ℝ} (hT : 1≤T) :
    ‖passiveDown square T‖≤8*unitBound^2/sqrt T := by
  unfold passiveDown
  have he : -I*(∫y in (-T)..T,passiveKernel square (1+(y:ℂ)*I))=
      -(I*(∫y in (-T)..T,passiveKernel square (1+(y:ℂ)*I))) := by ring
  rw [he,norm_neg]
  exact passive_vertical_bound square hT

theorem matrix_combination_bound (r c q : ℂ) :
    ‖r • regularMatrix+c • crossMatrix+q • recessiveMatrix‖≤2*‖r‖+3*‖c‖+‖q‖ := by
  have hr : ‖r • regularMatrix‖≤2*‖r‖ :=
    (norm_smul_le r regularMatrix).trans ((mul_le_mul_of_nonneg_left regular_matrix_bound (norm_nonneg r)).trans_eq (by ring))
  have hc : ‖c • crossMatrix‖≤3*‖c‖ :=
    (norm_smul_le c crossMatrix).trans ((mul_le_mul_of_nonneg_left cross_matrix_bound (norm_nonneg c)).trans_eq (by ring))
  have hq : ‖q • recessiveMatrix‖≤‖q‖ :=
    (norm_smul_le q recessiveMatrix).trans ((mul_le_mul_of_nonneg_left recessive_matrix_bound (norm_nonneg q)).trans_eq (by ring))
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hr hc)) hq)

theorem finite_bessel_difference (ell : ℕ) (T : ℝ) :
    finiteBesselOperator ell T-firstMatrix ell=
      stokesScalar ell • ((shiftedDown T-regularDownwardRayIntegral) • regularMatrix+
        passiveDown false T • crossMatrix+passiveDown true T • recessiveMatrix) := by
  unfold finiteBesselOperator firstMatrix
  rw [←stokes_scalar_integral ell]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- The actual finite Bessel matrix converges to its fully normalized
first matrix, with an explicit power tail and no desired matrix premise. -/
theorem finite_bessel_operator_error (ell : ℕ) : ∃C : ℝ,0<C ∧ ∀T : ℝ,1≤T →
    ‖finiteBesselOperator ell T-firstMatrix ell‖≤C/sqrt T := by
  obtain ⟨Cr,hCr,hr⟩ := actual_regular_contour_error
  let Cp := 8*unitBound^2
  let C := ‖stokesScalar ell‖*(2*Cr+4*Cp)+1
  have hCp : 0≤Cp := by dsimp [Cp];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro T hT
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hsum : ‖(shiftedDown T-regularDownwardRayIntegral) • regularMatrix+
        passiveDown false T • crossMatrix+passiveDown true T • recessiveMatrix‖≤(2*Cr+4*Cp)/sqrt T := by
    apply (matrix_combination_bound _ _ _).trans
    have h1 := mul_le_mul_of_nonneg_left (hr T hT) (by norm_num : (0:ℝ)≤2)
    have h2 := mul_le_mul_of_nonneg_left (passive_down_bound false hT) (by norm_num : (0:ℝ)≤3)
    have h3 := passive_down_bound true hT
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by dsimp [Cp];ring)
  rw [finite_bessel_difference]
  exact (norm_smul_le (stokesScalar ell) ((shiftedDown T-regularDownwardRayIntegral) • regularMatrix+
        passiveDown false T • crossMatrix+passiveDown true T • recessiveMatrix)).trans
    ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans (by
    have hid : ‖stokesScalar ell‖*((2*Cr+4*Cp)/sqrt T)=
      (‖stokesScalar ell‖*(2*Cr+4*Cp))/sqrt T := by ring
    rw [hid]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg T)
    dsimp [C]
    linarith))

end RWZ.QNMFirstCorrection
