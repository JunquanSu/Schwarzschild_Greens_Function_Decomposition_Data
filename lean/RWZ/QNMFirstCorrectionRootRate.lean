import RWZ.QNMFirstCorrectionRootTaylor

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- Internal scalar consequence of a proved first-model residual. The
selected physical consumer must discharge both residual and previous
root-displacement bounds from actual native theorems. -/
theorem root_refinement_from_residual (ell n : ℕ) {R C D : ℝ} {s : ℂ}
    (hR : 0<R) (_hC : 0≤C) (hD : 0≤D) (hs : s∈closedBall (center n) radius)
    (hd : ‖s-center n‖≤D/sqrt R) (hf : ‖firstIncidenceModel ell R s‖≤C/R) :
    ‖(s-center n)-firstRootShift ell R‖≤
      ((C+(4*π*D)^2+2*‖rootProfileCoefficient ell‖*(4*π*D))/(4*π))/R := by
  let z := -4*(π:ℂ)*I*(s-center n)
  let c := rootProfileCoefficient ell/(sqrt R:ℂ)
  let K := 4*π*D
  let B := K^2+2*‖rootProfileCoefficient ell‖*K
  have hK : 0≤K := by dsimp [K];positivity
  have hsq : 0<sqrt R := sqrt_pos.mpr hR
  have hzn : ‖z‖=4*π*‖s-center n‖ := by
    dsimp [z]
    simp only [norm_mul,norm_neg,norm_I,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,mul_one]
  have hz : ‖z‖≤K/sqrt R := by
    rw [hzn]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by dsimp [K];ring)
  have hc : ‖c‖=‖rootProfileCoefficient ell‖/sqrt R := by
    dsimp [c]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg R)]
  have hz2 : ‖z‖^2≤K^2/R := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by rw [div_pow,sq_sqrt hR.le])
  have hcross : ‖c‖*(2*‖z‖)≤(2*‖rootProfileCoefficient ell‖*K)/R := by
    rw [hc]
    have hh : (‖rootProfileCoefficient ell‖/sqrt R)*(2*‖z‖)≤
        (‖rootProfileCoefficient ell‖/sqrt R)*(2*(K/sqrt R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by norm_num))
      (div_nonneg (norm_nonneg _) hsq.le)
    exact hh.trans_eq (by field_simp [hsq.ne'];ring)
  have hrem : ‖firstIncidenceModel ell R s-(-z+c)‖≤B/R := by
    rw [first_incidence_translate]
    change ‖(1-Complex.exp z+c*Complex.exp z)-(-z+c)‖≤B/R
    exact (exp_profile_linear_error z c (root_phase_small n hs)).trans
      ((add_le_add hz2 hcross).trans_eq (by dsimp [B];ring))
  have hlin : ‖-z+c‖≤(C+B)/R := by
    have ht := norm_sub_le (firstIncidenceModel ell R s) (firstIncidenceModel ell R s-(-z+c))
    rw [show firstIncidenceModel ell R s-(firstIncidenceModel ell R s-(-z+c))=-z+c by ring] at ht
    exact ht.trans ((add_le_add hf hrem).trans_eq (by ring))
  have hid : 4*(π:ℂ)*I*((s-center n)-firstRootShift ell R)=-z+c := by
    rw [first_root_linear_identity ell n hR s]
    dsimp [z,c]
    ring
  rw [←hid,norm_mul,model_derivative_norm] at hlin
  have hdiv : ‖(s-center n)-firstRootShift ell R‖≤((C+B)/R)/(4*π) :=
    (le_div_iff₀ (by positivity : 0<4*π)).mpr (by nlinarith only [hlin])
  exact hdiv.trans_eq (by dsimp [B,K];ring)

end RWZ.QNMFirstCorrection
