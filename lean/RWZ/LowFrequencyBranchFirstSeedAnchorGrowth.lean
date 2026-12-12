import RWZ.LowFrequencyBranchFirstSeedHolomorphic

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

theorem actual_anchor_polynomial_growth (n : ℕ) :
    ∃ CB CC : ℝ,0<CB ∧ 0<CC ∧ ∀ r : ℂ,2≤‖r‖ →
      ‖radialPrimitive n r-radialPrimitive n 0‖≤CB*‖r‖^(n+1) ∧
      ‖SpatialForcing.radialLogPrimitive n r-SpatialForcing.radialLogPrimitive n 0‖≤CC*‖r‖^(n+2) := by
  obtain ⟨B,hB,hBg⟩ := SpatialForcing.actual_radial_primitive_growth n
  obtain ⟨C,hC,hCg⟩ := SpatialForcing.actual_radial_log_primitive_growth n
  let L := 1+Real.pi
  refine ⟨B+L+‖radialPrimitive n 0‖,
    L^2/2+C*2^(n+1)*(L+1)+‖SpatialForcing.radialLogPrimitive n 0‖,
    by dsimp [L];positivity,by dsimp [L];positivity,fun r hr => ?_⟩
  let x := ‖r‖
  have hx1 : 1≤x := by dsimp [x];linarith
  have hx0 : 0≤x := norm_nonneg r
  have hxpow : x≤x^(n+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (show 1≤n+1 by omega)
  have hxpow2 : x^2≤x^(n+2) := pow_le_pow_right₀ hx1 (by omega)
  have hone1 : 1≤x^(n+1) := one_le_pow₀ hx1
  have hone2 : 1≤x^(n+2) := one_le_pow₀ hx1
  have hlog := radial_log_linear_bound hr
  change ‖Complex.log (r-1)‖≤L*x at hlog
  constructor
  · have hb := (norm_sub_le (radialPrimitive n r) (radialPrimitive n 0)).trans
      (add_le_add_right (hBg r hx1) _)
    change ‖radialPrimitive n r-radialPrimitive n 0‖≤(B+L+‖radialPrimitive n 0‖)*x^(n+1)
    change ‖radialPrimitive n r-radialPrimitive n 0‖≤B*x^(n+1)+‖Complex.log (r-1)‖+‖radialPrimitive n 0‖ at hb
    calc
      _ ≤ B*x^(n+1)+L*x+‖radialPrimitive n 0‖ := hb.trans (by gcongr)
      _ ≤ B*x^(n+1)+L*x^(n+1)+‖radialPrimitive n 0‖*x^(n+1) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hxpow
          (by dsimp [L];positivity : 0≤L)) _)
          (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hone1 (norm_nonneg (radialPrimitive n 0))))
      _ = _ := by ring
  · have hc := (norm_sub_le (SpatialForcing.radialLogPrimitive n r)
      (SpatialForcing.radialLogPrimitive n 0)).trans (add_le_add_right (hCg r hr) _)
    have hl2 : ‖Complex.log (r-1)‖^2≤L^2*x^2 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) hlog 2).trans_eq (by ring)
    have htail : C*(2*x)^(n+1)*(‖Complex.log (r-1)‖+1)≤
        (C*2^(n+1)*(L+1))*x^(n+2) := by
      calc
        _ ≤ C*(2*x)^(n+1)*((L+1)*x) :=
          mul_le_mul_of_nonneg_left (by nlinarith : ‖Complex.log (r-1)‖+1≤(L+1)*x) (by positivity)
        _ = _ := by rw [mul_pow,show n+2=(n+1)+1 by omega,pow_succ];ring
    have hhead : ‖Complex.log (r-1)‖^2/2≤(L^2/2)*x^(n+2) := by
      calc
        _ ≤ (L^2*x^2)/2 := div_le_div_of_nonneg_right hl2 (by norm_num)
        _ = (L^2/2)*x^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hxpow2 (by positivity)
    have hzero := mul_le_mul_of_nonneg_left hone2 (norm_nonneg (SpatialForcing.radialLogPrimitive n 0))
    change ‖SpatialForcing.radialLogPrimitive n r-SpatialForcing.radialLogPrimitive n 0‖≤_
    change ‖SpatialForcing.radialLogPrimitive n r-SpatialForcing.radialLogPrimitive n 0‖≤
      (L^2/2+C*2^(n+1)*(L+1)+‖SpatialForcing.radialLogPrimitive n 0‖)*x^(n+2)
    change ‖SpatialForcing.radialLogPrimitive n r-SpatialForcing.radialLogPrimitive n 0‖≤
      ‖Complex.log (r-1)‖^2/2+C*(2*x)^(n+1)*(‖Complex.log (r-1)‖+1)+
        ‖SpatialForcing.radialLogPrimitive n 0‖ at hc
    exact hc.trans ((add_le_add (add_le_add hhead htail)
      (by simpa only [mul_one] using hzero)).trans_eq (by ring))

end RWZ.LowFrequencyBranchFirst.SeedBasis
