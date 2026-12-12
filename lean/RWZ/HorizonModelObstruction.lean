import RWZ.HorizonModelProduct

namespace RWZ
open PowerSeries Finset

theorem model_product_leading (P Q : PowerSeries ℝ) (m : ℕ)
    (hQ : ∀ j, j < m → coeff ℝ j Q = 0) :
    coeff ℝ m (P*Q) = coeff ℝ 0 P*coeff ℝ m Q := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (0,m)
  · intro ij hij hne
    have hs := Finset.mem_antidiagonal.mp hij
    have hj : ij.2 < m := by
      by_contra hh
      have hjm : ij.2 = m := by omega
      have hi0 : ij.1 = 0 := by omega
      exact hne (Prod.ext hi0 hjm)
    rw [hQ ij.2 hj,mul_zero]
  · simp

theorem model_unit_product_prefix (P Q : PowerSeries ℝ) (N : ℕ)
    (hP : coeff ℝ 0 P = 1) (hPQ : ∀ m, m < N → coeff ℝ m (P*Q) = 0) :
    ∀ m, m < N → coeff ℝ m Q = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hl : ∀ j, j < m → coeff ℝ j Q = 0 := fun j hj => ih j hj (hj.trans hm)
    have he := model_product_leading P Q m hl
    rw [hP,one_mul] at he
    exact he.symm.trans (hPQ m hm)

noncomputable def modelPotentialSeries (α : ℝ) : PowerSeries ℝ :=
  C ℝ α*X*(invOneSubPow ℝ 2).val

noncomputable def modelSourceResidual (N : ℕ) (α : ℝ) (B : PowerSeries ℝ) : PowerSeries ℝ :=
  modelEuler N B-modelPotentialSeries α*B

theorem model_potential_cancellation (α : ℝ) :
    (1-X)^2*modelPotentialSeries α = C ℝ α*X := by
  unfold modelPotentialSeries
  calc
    _ = C ℝ α*X*((1-X)^2*(invOneSubPow ℝ 2).val) := by ring
    _ = _ := by rw [one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℝ 0 2]; simp

theorem model_radial_residual (N : ℕ) (α : ℝ) (B : PowerSeries ℝ) :
    modelRadialOperator N α B = (1-X)^2*modelSourceResidual N α B := by
  unfold modelSourceResidual modelEuler modelTheta modelRadialOperator
  simp only [Derivation.leibniz,derivative_X,smul_eq_mul,mul_one]
  have hc : (1-X)^2*(modelPotentialSeries α*B) = C ℝ α*X*B := by
    rw [←mul_assoc,model_potential_cancellation]
  rw [mul_sub,hc]
  simp only [map_sub,map_one]
  ring

noncomputable def modelExactSeries (N : ℕ) (β : ℝ) : PowerSeries ℝ :=
  modelGauge β*modelHyperSeries N β

/-- The exact model gauge has zero source residual at every subresonant
index. This derives the source equation from the hypergeometric construction. -/
theorem model_source_low_coeff (N : ℕ) (β : ℝ) :
    ∀ m, m < N → coeff ℝ m (modelSourceResidual N (β*(β-1)) (modelExactSeries N β)) = 0 := by
  apply model_unit_product_prefix ((1-X)^2) _ N (by simp)
  intro m hm
  rw [←model_radial_residual]
  unfold modelExactSeries
  rw [model_gauge_operator,mul_assoc]
  have he := model_product_leading (modelGauge β*(1-X))
    (modelHyperOperator N β (modelHyperSeries N β)) m
    (fun j hj => model_hyper_low_coeff N β j (hj.trans hm))
  rw [←mul_assoc,he,model_hyper_low_coeff N β m hm,mul_zero]

/-- The first singular source residual is unchanged by the unit prefactor.
Its value is an exact finite hypergeometric coefficient, not an asymptotic. -/
theorem model_source_resonant_coeff (n : ℕ) (β : ℝ) :
    coeff ℝ (n+1) (modelSourceResidual (n+1) (β*(β-1)) (modelExactSeries (n+1) β)) =
      -(β+(n:ℝ))*(β-1)*modelHyperCoeff (n+1) β n := by
  have hl := model_source_low_coeff (n+1) β
  have hleft := model_product_leading ((1-X)^2)
    (modelSourceResidual (n+1) (β*(β-1)) (modelExactSeries (n+1) β)) (n+1) hl
  have hright := model_product_leading (modelGauge β*(1-X))
    (modelHyperOperator (n+1) β (modelHyperSeries (n+1) β)) (n+1)
    (fun j hj => model_hyper_low_coeff (n+1) β j hj)
  simp only [coeff_zero_eq_constantCoeff,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul] at hleft
  rw [←hleft,←model_radial_residual]
  unfold modelExactSeries
  rw [model_gauge_operator,hright,model_hyper_resonant_coeff]
  have hu : coeff ℝ 0 (modelGauge β*(1-X)) = 1 := by
    simpa only [coeff_zero_eq_constantCoeff,map_mul,map_sub,map_one,constantCoeff_X,sub_zero,mul_one] using model_gauge_unit β
  rw [hu,one_mul]

theorem model_source_resonant_product (n : ℕ) (β : ℝ) :
    coeff ℝ (n+1) (modelSourceResidual (n+1) (β*(β-1)) (modelExactSeries (n+1) β)) =
      modelRising β (n+1)*modelRising (1-β) (n+1)/(n.factorial:ℝ)^2 := by
  rw [model_source_resonant_coeff,model_hyper_last_formula,model_rising_reflect,
    model_rising_succ,model_rising_shift]
  have he : (1:ℝ)-β+1 = 2-β := by ring
  rw [he]
  have hs : (-1:ℝ)^n*(-1:ℝ)^n = 1 := by rw [←mul_pow]; norm_num
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hf]
  calc
    _ = -(β+(n:ℝ))*(β-1)*modelRising β n*modelRising (2-β) n*((-1:ℝ)^n*(-1:ℝ)^n) := by ring
    _ = _ := by rw [hs]; ring

theorem model_potential_coeff (α : ℝ) (m : ℕ) :
    coeff ℝ m (modelPotentialSeries α) = α*(m:ℝ) := by
  cases m with
  | zero => simp [modelPotentialSeries,mul_assoc]
  | succ n =>
    unfold modelPotentialSeries
    rw [mul_assoc,coeff_C_mul]
    have hx : coeff ℝ (n+1) (X*(invOneSubPow ℝ 2).val) =
        coeff ℝ n (invOneSubPow ℝ 2).val := by
      simpa only [pow_one] using coeff_X_pow_mul (invOneSubPow ℝ 2).val 1 n
    rw [hx]
    simp [invOneSubPow,coeff_mk,Nat.choose_one_right,Nat.add_comm]

theorem model_exact_unit (N : ℕ) (β : ℝ) :
    coeff ℝ 0 (modelExactSeries N β) = 1 := by
  simp [modelExactSeries,modelGauge,modelHyperSeries,modelGaugeCoeff,modelHyperCoeff]

theorem model_source_residual_coeff (N m : ℕ) (α : ℝ) (B : PowerSeries ℝ)
    (hm : 0 < m) (hB : coeff ℝ 0 B = 1) :
    coeff ℝ m (modelSourceResidual N α B) =
      (m:ℝ)*((m:ℝ)-(N:ℝ))*coeff ℝ m B-
        (α*(m:ℝ)+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℝ)*coeff ℝ l B) := by
  have hc : coeff ℝ m (modelPotentialSeries α*B) =
      α*(m:ℝ)+∑ l ∈ Ico 1 m, α*((m-l:ℕ):ℝ)*coeff ℝ l B := by
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [model_potential_coeff]
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero]
    rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
    simp only [sum_range_one,Nat.sub_zero,hB,one_mul]
    congr 1
    apply sum_congr rfl
    intro l hl
    ring
  rw [modelSourceResidual,map_sub,model_euler_coeff,hc]

noncomputable def modelExactSequence (N : ℕ) (β : ℝ) (m : ℕ) : ℂ :=
  (coeff ℝ m (modelExactSeries N β):ℝ)

/-- Exact source recurrence used by the already checked finite stability
theorem, now supplied by an actual constructed model sequence. -/
theorem model_exact_recurrence (N : ℕ) (β : ℝ) (m : ℕ) (hm : 0 < m) (hmN : m < N) :
    (m:ℂ)*((N:ℂ)-(m:ℂ))*modelExactSequence N β m =
      -(((β*(β-1):ℝ):ℂ)*(m:ℂ)+∑ l ∈ Ico 1 m,
        ((β*(β-1):ℝ):ℂ)*((m-l:ℕ):ℂ)*modelExactSequence N β l) := by
  have hr := model_source_low_coeff N β m hmN
  rw [model_source_residual_coeff N m (β*(β-1)) _ hm (model_exact_unit N β)] at hr
  have he : (m:ℝ)*((N:ℝ)-(m:ℝ))*coeff ℝ m (modelExactSeries N β) =
      -(β*(β-1)*(m:ℝ)+∑ l ∈ Ico 1 m,
        β*(β-1)*((m-l:ℕ):ℝ)*coeff ℝ l (modelExactSeries N β)) := by
    nlinarith [hr]
  unfold modelExactSequence
  exact_mod_cast he

/-- Exact model obstruction, with the physical 2N finite normalization.
This is the missing model recurrence-to-product interface, not a physical
RW/Z coefficient estimate. -/
theorem model_exact_obstruction (n : ℕ) (β : ℝ) :
    horizonObstruction (fun j => ((β*(β-1):ℝ):ℂ)*(j:ℂ))
      (modelExactSequence (n+1) β) (n+1) = (modelProductResidue β (n+1):ℂ) := by
  have hr := model_source_resonant_product n β
  rw [model_source_residual_coeff (n+1) (n+1) (β*(β-1)) _ (by omega)
    (model_exact_unit (n+1) β)] at hr
  simp only [sub_self,mul_zero,zero_mul,zero_sub] at hr
  have he : (β*(β-1)*((n:ℝ)+1)+∑ l ∈ Ico 1 (n+1),
      β*(β-1)*(((n+1)-l:ℕ):ℝ)*coeff ℝ l (modelExactSeries (n+1) β))/
      (2*((n:ℝ)+1)) = modelProductResidue β (n+1) := by
    unfold modelProductResidue
    simp only [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have hrr : -(β*(β-1)*((n:ℝ)+1)+∑ l ∈ Ico 1 (n+1),
      β*(β-1)*(((n+1)-l:ℕ):ℝ)*coeff ℝ l (modelExactSeries (n+1) β)) =
      modelRising β (n+1)*modelRising (1-β) (n+1)/(n.factorial:ℝ)^2 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hr
    have hneg : β*(β-1)*((n:ℝ)+1)+∑ l ∈ Ico 1 (n+1),
      β*(β-1)*(((n+1)-l:ℕ):ℝ)*coeff ℝ l (modelExactSeries (n+1) β) =
      -(modelRising β (n+1)*modelRising (1-β) (n+1)/(n.factorial:ℝ)^2) := by linarith
    rw [hneg]
    field_simp [hn,hf]
    <;> ring <;> simp
  unfold horizonObstruction modelExactSequence
  dsimp only
  push_cast
  have hce := congrArg (fun t : ℝ => (t:ℂ)) he
  push_cast at hce
  simpa only [Nat.cast_add,Nat.cast_one] using hce

theorem model_exact_obstruction_z (n : ℕ) :
    horizonObstruction (fun j => (-1/4:ℂ)*(j:ℂ))
      (modelExactSequence (n+1) (1/2)) (n+1) = (horizonModelZ (n+1):ℂ) := by
  have h := model_exact_obstruction n (1/2)
  rw [model_product_z] at h
  norm_num at h ⊢
  exact h

theorem model_exact_obstruction_rw (n : ℕ) :
    horizonObstruction (fun j => (3/4:ℂ)*(j:ℂ))
      (modelExactSequence (n+1) (-1/2)) (n+1) = (horizonModelRW (n+1):ℂ) := by
  have h := model_exact_obstruction n (-1/2)
  rw [model_product_rw] at h
  norm_num at h ⊢
  exact h
end RWZ
