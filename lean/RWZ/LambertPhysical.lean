import RWZ.LambertAnalytic

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

theorem exterior_rho_exponential_offset (X : ℝ) :
    exteriorRho X-1 = Real.exp (X-exteriorRho X) := by
  have hi := exterior_inverse X
  have hp : 0 < exteriorRho X-1 := by linarith [exterior_rho_gt_one X]
  have hl : Real.log (exteriorRho X-1) = X-exteriorRho X := by
    unfold tortoise at hi
    linarith
  rw [←hl,Real.exp_log hp]

/-- Identify the complex disk inverse with the actual real exterior tortoise
inverse where the source horizon coordinate z=-exp(X) lies in the unit disk. -/
theorem physical_complex_rho_exterior (X : ℝ) (hX : X < 0) :
    physicalComplexRho (-(Real.exp X:ℂ)) = (exteriorRho X:ℂ) := by
  have hp := exterior_rho_gt_one X
  have hE : Real.exp X < 1 := Real.exp_lt_one_iff.mpr hX
  have hz : ‖-(Real.exp X:ℂ)‖ < 1 := by
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos X)] using hE
  have ht : ‖(1-(exteriorRho X:ℂ))‖ ≤ 1 := by
    have he : exteriorRho X-1 < 1 := by
      rw [exterior_rho_exponential_offset]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hc : (1-(exteriorRho X:ℂ)) = ((1-exteriorRho X:ℝ):ℂ) := by push_cast; rfl
    rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
    linarith
  have heR : 1-exteriorRho X = -Real.exp X*Real.exp (-exteriorRho X) := by
    rw [neg_mul,←Real.exp_add]
    have ho := exterior_rho_exponential_offset X
    rw [show X+-exteriorRho X = X-exteriorRho X by ring,←ho]
    ring
  have he : (1-(exteriorRho X:ℂ)) =
      -(Real.exp X:ℂ)*Complex.exp ((1-(exteriorRho X:ℂ))-1) := by
    have hc := congrArg (fun t : ℝ => (t:ℂ)) heR
    push_cast at hc
    rw [Complex.ofReal_exp]
    convert hc using 1 <;> congr 2 <;> ring
  have hu := physical_lambert_unique (-(Real.exp X:ℂ)) (1-(exteriorRho X:ℂ)) hz ht he
  unfold physicalComplexRho
  rw [←hu]
  ring

noncomputable def complexRWPotential (L : ℝ) (ρ : ℂ) : ℂ :=
  (ρ-1)*((L:ℂ)*ρ-3)/ρ^4

noncomputable def complexZerilliPotential (lam : ℝ) (ρ : ℂ) : ℂ :=
  (ρ-1)*(8*(lam:ℂ)^2*((lam:ℂ)+1)*ρ^3+12*(lam:ℂ)^2*ρ^2+18*(lam:ℂ)*ρ+9)/
    (ρ^4*(2*(lam:ℂ)*ρ+3)^2)

theorem complex_rw_real_exterior (L X : ℝ) :
    complexRWPotential L (exteriorRho X:ℂ) = (physicalRW L X:ℂ) := by
  have hn : (exteriorRho X:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  unfold complexRWPotential physicalRW rwPotential exteriorZ
  push_cast
  field_simp [hn]
  <;> ring <;> simp

theorem complex_zerilli_real_exterior (lam X : ℝ) (hlam : 0 < lam) :
    complexZerilliPotential lam (exteriorRho X:ℂ) = (physicalZerilli lam X:ℂ) := by
  have hn : (exteriorRho X:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have hd : 2*(lam:ℂ)*(exteriorRho X:ℂ)+3 ≠ 0 := by
    have hh : 0 < 2*lam*exteriorRho X+3 := by
      have hp : 0 < exteriorRho X := lt_trans zero_lt_one (exterior_rho_gt_one X)
      positivity
    exact_mod_cast (ne_of_gt hh)
  have hi : 2*(lam:ℂ)+3*(exteriorRho X:ℂ)⁻¹ ≠ 0 := by
    intro he
    apply hd
    calc
      _ = (2*(lam:ℂ)+3*(exteriorRho X:ℂ)⁻¹)*(exteriorRho X:ℂ) := by field_simp [hn]
      _ = 0 := by rw [he,zero_mul]
  unfold complexZerilliPotential physicalZerilli zerilliPotential exteriorZ
  push_cast
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hd)) (pow_ne_zero 2 hi)).mpr
  field_simp [hn]
  <;> ring

noncomputable def physicalComplexRW (L : ℝ) (z : ℂ) : ℂ := complexRWPotential L (physicalComplexRho z)
noncomputable def physicalComplexZerilli (lam : ℝ) (z : ℂ) : ℂ := complexZerilliPotential lam (physicalComplexRho z)

theorem physical_complex_rw_source (L X : ℝ) (hX : X < 0) :
    physicalComplexRW L (-(Real.exp X:ℂ)) = (physicalRW L X:ℂ) := by
  unfold physicalComplexRW
  rw [physical_complex_rho_exterior X hX,complex_rw_real_exterior]

theorem physical_complex_zerilli_source (lam X : ℝ) (hlam : 0 < lam) (hX : X < 0) :
    physicalComplexZerilli lam (-(Real.exp X:ℂ)) = (physicalZerilli lam X:ℂ) := by
  unfold physicalComplexZerilli
  rw [physical_complex_rho_exterior X hX,complex_zerilli_real_exterior lam X hlam]

theorem physical_complex_rw_analytic (L : ℝ) :
    AnalyticOnNhd ℂ (physicalComplexRW L) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hρ := physical_complex_rho_analytic z hz
  have hn := physical_complex_rho_ne_zero z (by simpa only [mem_ball,dist_zero_right] using hz)
  unfold physicalComplexRW complexRWPotential
  exact ((hρ.sub analyticAt_const).mul (analyticAt_const.mul hρ |>.sub analyticAt_const)).div
    (hρ.pow 4) (pow_ne_zero 4 hn)

theorem physical_complex_zerilli_analytic {lam : ℝ} (hlam : 0 < lam) :
    AnalyticOnNhd ℂ (physicalComplexZerilli lam) (Metric.ball (0:ℂ) 1) := by
  intro z hz
  have hρ := physical_complex_rho_analytic z hz
  have hd : ‖z‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hz
  have hn := physical_complex_rho_ne_zero z hd
  have hp := physical_zerilli_lambert_pole_excluded hlam z hd
  have hden : 2*(lam:ℂ)*physicalComplexRho z+3 ≠ 0 := by
    intro he
    apply hp
    have hh : (2:ℂ)*((lam:ℂ)*physicalComplexRho z+3/2) = 0 := by calc
      _ = 2*(lam:ℂ)*physicalComplexRho z+3 := by ring
      _ = 0 := he
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  unfold physicalComplexZerilli complexZerilliPotential
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · exact mul_ne_zero (pow_ne_zero 4 hn) (pow_ne_zero 2 hden)
end RWZ
