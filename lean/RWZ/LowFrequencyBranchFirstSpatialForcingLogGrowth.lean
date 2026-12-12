import RWZ.LowFrequencyBranchFirstSpatialForcingGrowth

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

theorem actual_radial_log_primitive_growth (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖radialLogPrimitive n r‖≤‖Complex.log (r-1)‖^2/2+
        C*(2*‖r‖)^(n+1)*(‖Complex.log (r-1)‖+1) := by
  let weight := fun j k : ℕ => ‖(j.choose k:ℂ)‖*
    (‖(((k+1:ℕ):ℂ))⁻¹‖+‖((((k+1:ℕ):ℂ))^2)⁻¹‖)
  let C := (∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),weight j k)+1
  have hw (j k : ℕ) : 0≤weight j k := by dsimp [weight];positivity
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,fun r hr => ?_⟩
  let M := (2*‖r‖)^(n+1)*(‖Complex.log (r-1)‖+1)
  have hM : 0≤M := by dsimp [M];positivity
  have hterm (j : ℕ) (hj : j∈Finset.range (n+1)) (k : ℕ) (hk : k∈Finset.range (j+1)) :
      ‖(j.choose k:ℂ)*powerLogPrimitive k r‖≤weight j k*M := by
    have hkn : k≤n := by have hj':=Finset.mem_range.mp hj;have hk':=Finset.mem_range.mp hk;omega
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (actual_power_log_growth k n hkn hr) (norm_nonneg _)).trans_eq
    dsimp [weight,M]
    ring
  have hsum : ‖∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),
      (j.choose k:ℂ)*powerLogPrimitive k r‖≤C*M := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1),‖∑ k ∈ Finset.range (j+1),(j.choose k:ℂ)*powerLogPrimitive k r‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),‖(j.choose k:ℂ)*powerLogPrimitive k r‖ :=
        Finset.sum_le_sum (fun j _ => norm_sum_le _ _)
      _ ≤ ∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),weight j k*M :=
        Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk => hterm j hj k hk))
      _ = (∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),weight j k)*M := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
      _ ≤ C*M := mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hM
  have hhead : ‖Complex.log (r-1)^2/(2:ℂ)‖=‖Complex.log (r-1)‖^2/2 := by
    rw [norm_div,norm_pow]
    norm_num
  dsimp only [radialLogPrimitive]
  exact (norm_add_le _ _).trans (by
    rw [hhead]
    simpa only [M,mul_assoc] using add_le_add_left hsum (‖Complex.log (r-1)‖^2/2))

/-- A global complex radial bound for the exact first-kernel primitive.
All polynomial and logarithmic factors remain explicit for the actual
spatial exterior estimate; no vertical-ray constant is substituted. -/
theorem actual_kernel_primitive_growth (n : ℕ) (a : ℂ) :
    ∃ CB CC : ℝ,0<CB ∧ 0<CC ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖kernelPrimitive n a r‖≤
        (CB*‖r‖^(n+1)+‖Complex.log (r-1)‖+‖radialPrimitive n a‖)*‖Complex.log (r-1)‖+
          ‖Complex.log (r-1)‖^2/2+CC*(2*‖r‖)^(n+1)*(‖Complex.log (r-1)‖+1)+‖radialLogPrimitive n a‖ := by
  obtain ⟨CB,hCB,hB⟩ := actual_radial_primitive_growth n
  obtain ⟨CC,hCC,hC⟩ := actual_radial_log_primitive_growth n
  refine ⟨CB,CC,hCB,hCC,fun r hr => ?_⟩
  have hb : ‖radialPrimitive n r-radialPrimitive n a‖≤
      CB*‖r‖^(n+1)+‖Complex.log (r-1)‖+‖radialPrimitive n a‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (hB r (by linarith)) _)
  have hc : ‖radialLogPrimitive n r-radialLogPrimitive n a‖≤
      ‖Complex.log (r-1)‖^2/2+CC*(2*‖r‖)^(n+1)*(‖Complex.log (r-1)‖+1)+‖radialLogPrimitive n a‖ :=
    (norm_sub_le _ _).trans (add_le_add_right (hC r hr) _)
  dsimp only [kernelPrimitive]
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hc).trans_eq (by ring))

end RWZ.LowFrequencyBranchFirst.SpatialForcing
