import RWZ.LowFrequencyBranchFirstSpatialForcingAnalytic

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

private theorem finite_power_bound (c : ℕ→ℂ) (n m : ℕ)
    (hdeg : ∀ j ∈ Finset.range n,j+1≤m) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,1≤‖r‖ →
      ‖∑ j ∈ Finset.range n,c j*r^(j+1)‖≤C*‖r‖^m := by
  let C := (∑ j ∈ Finset.range n,‖c j‖)+1
  refine ⟨C,by dsimp [C];positivity,fun r hr => ?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range n,‖c j*r^(j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n,‖c j‖*‖r‖^m := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (hdeg j hj)) (norm_nonneg _)
    _ = (∑ j ∈ Finset.range n,‖c j‖)*‖r‖^m := (Finset.sum_mul _ _ _).symm
    _ ≤ C*‖r‖^m := mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (by positivity)

theorem actual_radial_primitive_growth (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,1≤‖r‖ →
      ‖radialPrimitive n r‖≤C*‖r‖^(n+1)+‖Complex.log (r-1)‖ := by
  obtain ⟨C,hC,hbound⟩ := finite_power_bound (fun j => (1:ℂ)/((j+1:ℕ):ℂ)) (n+1) (n+1)
    (by intro j hj;have hh:=Finset.mem_range.mp hj;omega)
  refine ⟨C,hC,fun r hr => ?_⟩
  have he : (∑ j ∈ Finset.range (n+1),r^(j+1)/((j+1:ℕ):ℂ))=
      ∑ j ∈ Finset.range (n+1),((1:ℂ)/((j+1:ℕ):ℂ))*r^(j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ ≤ ‖∑ j ∈ Finset.range (n+1),r^(j+1)/((j+1:ℕ):ℂ)‖+‖Complex.log (r-1)‖ := norm_add_le _ _
    _ ≤ _ := by rw [he];exact add_le_add_right (hbound r hr) _

/-- The lower-degree part after removing the EXACT leading term of
B_n. Its logarithmic growth remains explicit, with no ray-only bound. -/
theorem actual_radial_primitive_leading_remainder (n : ℕ) (a : ℂ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,1≤‖r‖ →
      ‖((n+1:ℕ):ℂ)*(radialPrimitive n r-radialPrimitive n a)-r^(n+1)‖≤
        ‖((n+1:ℕ):ℂ)‖*(C*‖r‖^n+‖Complex.log (r-1)‖+‖radialPrimitive n a‖) := by
  obtain ⟨C,hC,hbound⟩ := finite_power_bound (fun j => (1:ℂ)/((j+1:ℕ):ℂ)) n n
    (by intro j hj;have hh:=Finset.mem_range.mp hj;omega)
  refine ⟨C,hC,fun r hr => ?_⟩
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : ((n+1:ℕ):ℂ)*(radialPrimitive n r-radialPrimitive n a)-r^(n+1)=
      ((n+1:ℕ):ℂ)*((∑ j ∈ Finset.range n,((1:ℂ)/((j+1:ℕ):ℂ))*r^(j+1))+
        Complex.log (r-1)-radialPrimitive n a) := by
    rw [radialPrimitive,Finset.sum_range_succ]
    have hs : (∑ j ∈ Finset.range n,r^(j+1)/((j+1:ℕ):ℂ))=
        ∑ j ∈ Finset.range n,((1:ℂ)/((j+1:ℕ):ℂ))*r^(j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    generalize hd : ((n+1:ℕ):ℂ)=d
    have hdne : d≠0 := by rw [←hd];exact hn
    field_simp [hdne]
    ring
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add_right
    ((norm_add_le _ _).trans (add_le_add_right (hbound r hr) _)) _)

theorem actual_power_log_growth (k n : ℕ) (hkn : k≤n) {r : ℂ} (hr : 2≤‖r‖) :
    ‖powerLogPrimitive k r‖≤(2*‖r‖)^(n+1)*
      (‖(((k+1:ℕ):ℂ))⁻¹‖+‖((((k+1:ℕ):ℂ))^2)⁻¹‖)*(‖Complex.log (r-1)‖+1) := by
  have hq : ‖r-1‖≤2*‖r‖ := by
    have hh := norm_sub_le r (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have hpow : ‖r-1‖^(k+1)≤(2*‖r‖)^(n+1) :=
    (pow_le_pow_left₀ (norm_nonneg _) hq (k+1)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hsum : ‖Complex.log (r-1)/((k+1:ℕ):ℂ)-1/((k+1:ℕ):ℂ)^2‖≤
      (‖(((k+1:ℕ):ℂ))⁻¹‖+‖((((k+1:ℕ):ℂ))^2)⁻¹‖)*(‖Complex.log (r-1)‖+1) := by
    have hh := norm_sub_le (Complex.log (r-1)/((k+1:ℕ):ℂ)) (1/((k+1:ℕ):ℂ)^2)
    simp only [div_eq_mul_inv,norm_mul,norm_one,one_mul] at hh ⊢
    nlinarith [norm_nonneg (((k+1:ℕ):ℂ))⁻¹,mul_nonneg (norm_nonneg ((((k+1:ℕ):ℂ))^2)⁻¹) (norm_nonneg (Complex.log (r-1)))]
  dsimp only [powerLogPrimitive]
  rw [norm_mul,norm_pow]
  exact (mul_le_mul hpow hsum (norm_nonneg _) (by positivity)).trans_eq (by ring)

end RWZ.LowFrequencyBranchFirst.SpatialForcing
