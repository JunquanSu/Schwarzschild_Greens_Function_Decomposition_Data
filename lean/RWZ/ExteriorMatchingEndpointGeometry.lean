import RWZ.ExteriorMatchingEndpointMass

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex

noncomputable def gap (R : ℝ) : ℝ := 1/Real.sqrt R
noncomputable def matchingTime (R B : ℝ) : ℝ := B-Real.pi-gap R
noncomputable def matchingPoint (R : ℝ) : ℂ := ((1/R:ℝ):ℂ)+Complex.I*((Real.pi+gap R:ℝ):ℂ)

theorem gap_positive {R : ℝ} (hR : 0 < R) : 0 < gap R := one_div_pos.mpr (Real.sqrt_pos.mpr hR)

theorem gap_le_one {R : ℝ} (hR : 1 ≤ R) : gap R ≤ 1 := by
  have hs : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  exact (div_le_one (by linarith : 0 < Real.sqrt R)).mpr hs

theorem matching_time_control {R B : ℝ} (hR : 1 ≤ R) (hB : Real.pi+1 ≤ B) :
    0 ≤ matchingTime R B ∧ matchingTime R B ≤ B := by
  have hδ := gap_le_one hR
  have hδ0 := gap_positive (by linarith : 0 < R)
  have hπ0 := Real.pi_pos
  dsimp [matchingTime]
  constructor <;> linarith

theorem matching_descent_point (R B : ℝ) :
    ExteriorCollar.descentPoint (1/R) B 1 (matchingTime R B) = matchingPoint R := by
  unfold ExteriorCollar.descentPoint ExteriorCollar.base ExteriorJost.speed matchingTime matchingPoint
  push_cast
  ring

theorem radius_gap_identity {R : ℝ} (hR : 0 < R) : R*gap R = Real.sqrt R := by
  have hs := Real.sq_sqrt hR.le
  have hsn := ne_of_gt (Real.sqrt_pos.mpr hR)
  unfold gap
  field_simp

theorem inverse_radius_small {R b : ℝ} (hb : 0 < b) (hR : 0 < R) (hRb : 1/b ≤ R) : 1/R ≤ b := by
  apply (div_le_iff₀ hR).mpr
  have hh := (div_le_iff₀ hb).mp hRb
  nlinarith

theorem free_phase_bound {k : ℂ} {a B t : ℝ} (ha : 0 ≤ a) (hk : |k.re| ≤ a)
    (ht : 0 ≤ t) (hTB : t ≤ B) : ‖Complex.exp (k*(t:ℂ))‖ ≤ Real.exp (a*B) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self k.re) ht).trans
    (mul_le_mul hk hTB ht ha)

end RWZ.ExteriorMatchingEndpoint
