import RWZ.LowFrequencyBranchFirstSpatialForcingLogGrowth

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

private theorem linear_majorant {B a V L : ℝ} (hB : 0≤B) (ha : 0≤a)
    (hV : 1≤V) (hL : 0≤L) :
    B*V+L+a≤(B+a+1)*V*(L+1)^2 := by
  let H := (L+1)^2
  have hH : 1≤H := by dsimp [H];nlinarith
  have hLH : L≤H := by dsimp [H];nlinarith [sq_nonneg L]
  have hVH : H≤V*H := by nlinarith [mul_nonneg (by linarith : 0≤V-1) (by linarith : 0≤H)]
  have hV1 : V≤V*H := by nlinarith [mul_nonneg (by linarith : 0≤V) (by linarith : 0≤H-1)]
  have hb := mul_le_mul_of_nonneg_left hV1 hB
  have hl := hLH.trans hVH
  have ha' := mul_le_mul_of_nonneg_left (hH.trans hVH) ha
  dsimp [H] at hb hl ha'
  nlinarith

private theorem quadratic_majorant {B C a b V L : ℝ}
    (hB : 0≤B) (hC : 0≤C) (ha : 0≤a) (hb : 0≤b) (hV : 1≤V) (hL : 0≤L) :
    (B*V+L+a)*L+L^2/2+C*V*(L+1)+b≤(B+C+a+b+2)*V*(L+1)^2 := by
  let H := (L+1)^2
  have hH : 1≤H := by dsimp [H];nlinarith
  have hLH : L≤H := by dsimp [H];nlinarith [sq_nonneg L]
  have hL2 : L^2≤H := by dsimp [H];nlinarith
  have hL1 : L+1≤H := by dsimp [H];nlinarith [sq_nonneg L]
  have hVH : H≤V*H := by nlinarith [mul_nonneg (by linarith : 0≤V-1) (by linarith : 0≤H)]
  have h1 := mul_le_mul_of_nonneg_left hLH (mul_nonneg hB (by linarith : 0≤V))
  have h2 : L^2+L^2/2≤2*V*H := by linarith
  have h3 := mul_le_mul_of_nonneg_left (hLH.trans hVH) ha
  have h4 := mul_le_mul_of_nonneg_left hL1 (mul_nonneg hC (by linarith : 0≤V))
  have h5 := mul_le_mul_of_nonneg_left (hH.trans hVH) hb
  dsimp [H] at h1 h2 h3 h4 h5
  nlinarith

theorem actual_kernel_primitive_log_square_bound (n : ℕ) (a : ℂ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖kernelPrimitive n a r‖≤C*‖r‖^(n+1)*(‖Complex.log (r-1)‖+1)^2 := by
  obtain ⟨CB,CC,hCB,hCC,hbound⟩ := actual_kernel_primitive_growth n a
  let C := CB+CC*2^(n+1)+‖radialPrimitive n a‖+‖radialLogPrimitive n a‖+2
  refine ⟨C,by dsimp [C];positivity,fun r hr => ?_⟩
  have hV : 1≤‖r‖^(n+1) := one_le_pow₀ (by linarith : 1≤‖r‖)
  have hm := quadratic_majorant hCB.le (by positivity : 0≤CC*2^(n+1))
    (norm_nonneg (radialPrimitive n a)) (norm_nonneg (radialLogPrimitive n a)) hV
    (norm_nonneg (Complex.log (r-1)))
  apply (hbound r hr).trans
  rw [mul_pow]
  convert hm using 1
  · ring

theorem actual_leading_remainder_log_square_bound (n : ℕ) (a : ℂ) :
    ∃ C : ℝ,0<C ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖((n+1:ℕ):ℂ)*(radialPrimitive n r-radialPrimitive n a)-r^(n+1)‖≤
        C*‖r‖^n*(‖Complex.log (r-1)‖+1)^2 := by
  obtain ⟨CB,hCB,hbound⟩ := actual_radial_primitive_leading_remainder n a
  have hcn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc : 0<‖((n+1:ℕ):ℂ)‖ := norm_pos_iff.mpr hcn
  let C := ‖((n+1:ℕ):ℂ)‖*(CB+‖radialPrimitive n a‖+1)
  refine ⟨C,by dsimp [C];positivity,fun r hr => ?_⟩
  have hV : 1≤‖r‖^n := one_le_pow₀ (by linarith : 1≤‖r‖)
  have hm := mul_le_mul_of_nonneg_left
    (linear_majorant hCB.le (norm_nonneg (radialPrimitive n a)) hV (norm_nonneg (Complex.log (r-1)))) hc.le
  apply (hbound r (by linarith)).trans
  convert hm using 1
  dsimp [C]
  ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
