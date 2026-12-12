import RWZ.HorizonUniformOut
import RWZ.PhysicalHorizonDisk

namespace RWZ
open Real Complex Set Filter Finset PowerSeries
open scoped Topology

noncomputable def horizonOutCoefficientMass (W : ℂ → ℂ) (q : ℝ) : ℝ :=
  ∑' j : ℕ, ‖physicalTaylorCoeff W j‖*q^j

noncomputable def horizonOutCoefficientNorm (W : ℂ → ℂ) (s : ℂ) (q : ℝ) : ℝ :=
  ∑' j : ℕ, ‖physicalFrobeniusCoeff (physicalTaylorCoeff W) (-s) j‖*q^j

/-- Weighted absolute summability follows from the actual analytic input,
including polynomial Euler weights of every fixed order. -/
theorem horizon_out_weighted_coefficients_summable {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (s : ℂ)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable (fun m : ℕ => (m:ℝ)^k*
      ‖physicalFrobeniusCoeff (physicalTaylorCoeff W) (-s) m‖*q^m) := by
  have hz : ‖(q:ℂ)‖ < 1 := by simpa [abs_of_nonneg hq] using hq1
  obtain ⟨C,R,hC,hR,hw,hrq⟩ := physical_taylor_evaluation_majorant hW hz
  have hRq : R*q < 1 := by simpa [abs_of_nonneg hq] using hrq
  obtain ⟨P,hP,hb⟩ := physical_frobenius_exponential_bound (physicalTaylorCoeff W) (-s) hC hR hw
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hR.le hq)])).mul_left P
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ hg
  intro m
  calc
    _ ≤ (m:ℝ)^k*(P*R^m)*q^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem horizon_out_potential_coefficients_summable {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun j : ℕ => ‖physicalTaylorCoeff W j‖*q^j) := by
  have ht := physical_taylor_hasSum_unit_disk hW
    (z := (q:ℂ)) (by simpa [abs_of_nonneg hq] using hq1)
  have hh := summable_norm_iff.mpr ht.summable
  simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq] using hh

private theorem out_coefficient_convolution (w : ℕ → ℂ) (s : ℂ) (hw0 : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)-2*s ≠ 0) (m : ℕ) :
    (m:ℂ)*((m:ℂ)-2*s)*physicalFrobeniusCoeff w (-s) m =
      ∑ p ∈ antidiagonal m, w p.1*physicalFrobeniusCoeff w (-s) p.2 := by
  have hnon : ∀ m : ℕ, 0 < m → (m:ℂ)+2*(-s) ≠ 0 := by
    intro m hm
    simpa only [mul_neg,sub_eq_add_neg] using hs m hm
  have hh := congrArg (coeff ℂ m) (physical_frobenius_formal_solution w (-s) hw0 hnon)
  rw [physicalFrobeniusOperator,map_sub,map_add,coeff_C_mul,
    physical_euler_coeff,physical_euler_coeff,coeff_mul] at hh
  simp only [physicalFrobeniusSeries,coeff_mk,map_zero] at hh
  linear_combination hh

private theorem out_weighted_coefficient_le (w : ℕ → ℂ) (s : ℂ) (hw0 : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)-2*s ≠ 0) {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q)
    (m : ℕ) (hm : 0 < m)
    (hinv : ‖((m:ℂ)*((m:ℂ)-2*s))⁻¹‖ ≤ A) :
    ‖physicalFrobeniusCoeff w (-s) m‖*q^m ≤
      A*∑ p ∈ antidiagonal m,
        (‖w p.1‖*q^p.1)*(‖physicalFrobeniusCoeff w (-s) p.2‖*q^p.2) := by
  let b := physicalFrobeniusCoeff w (-s)
  have hc : (m:ℂ)*((m:ℂ)-2*s) ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') (hs m hm)
  have he : b m = ((m:ℂ)*((m:ℂ)-2*s))⁻¹*
      (∑ p ∈ antidiagonal m, w p.1*b p.2) := by
    apply mul_left_cancel₀ hc
    rw [mul_inv_cancel_left₀ hc]
    exact out_coefficient_convolution w s hw0 hs m
  have hn : ‖∑ p ∈ antidiagonal m, w p.1*b p.2‖ ≤
      ∑ p ∈ antidiagonal m, ‖w p.1‖*‖b p.2‖ := by
    simpa only [norm_mul] using norm_sum_le (antidiagonal m) (fun p => w p.1*b p.2)
  change ‖b m‖*q^m ≤ _
  rw [he,norm_mul]
  calc
    _ ≤ (A*(∑ p ∈ antidiagonal m, ‖w p.1‖*‖b p.2‖))*q^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul hinv hn (norm_nonneg _) hA) (by positivity)
    _ = _ := by
      rw [mul_assoc,sum_mul]
      congr 1
      apply sum_congr rfl
      intro p hp
      rw [←mem_antidiagonal.mp hp,pow_add]
      dsimp [b]
      ring

/-- Summing the actual recurrence gives a genuine l1 contraction inequality.
The coefficient inverse premise here is a geometric frequency estimate;
the common-circle corollary below discharges it explicitly. -/
theorem horizon_out_norm_contraction_inequality {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)-2*s ≠ 0) {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hinv : ∀ m : ℕ, 0 < m → ‖((m:ℂ)*((m:ℂ)-2*s))⁻¹‖ ≤ A) :
    horizonOutCoefficientNorm W s q ≤
      1+A*horizonOutCoefficientMass W q*horizonOutCoefficientNorm W s q := by
  let w := physicalTaylorCoeff W
  let a := fun j : ℕ => ‖w j‖*q^j
  let b := fun j : ℕ => ‖physicalFrobeniusCoeff w (-s) j‖*q^j
  let c := fun m : ℕ => ∑ p ∈ antidiagonal m, a p.1*b p.2
  have ha : Summable a := horizon_out_potential_coefficients_summable hW hq hq1
  have hb : Summable b := by
    simpa only [pow_zero,one_mul] using horizon_out_weighted_coefficients_summable hW s hq hq1 0
  have hp := Summable.mul_of_nonneg ha hb (fun j => by dsimp [a]; positivity)
    (fun j => by dsimp [b]; positivity)
  have hc : Summable c := summable_sum_mul_antidiagonal_of_summable_mul hp
  have hid : (∑' m, c m) = (∑' j, a j)*(∑' j, b j) :=
    (ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hp).symm
  have hw0 : w 0 = 0 := by simpa [w,physicalTaylorCoeff] using hW0
  have hδ : Summable (fun m : ℕ => if m = 0 then (1:ℝ) else 0) :=
    (hasSum_ite_eq (0:ℕ) (1:ℝ)).summable
  have hpoint (m : ℕ) : b m ≤ (if m = 0 then (1:ℝ) else 0)+A*c m := by
    by_cases hm : m = 0
    · subst m
      simp [a,b,c,hw0,physical_frobenius_unit]
    · have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      simpa only [if_neg hm,zero_add] using out_weighted_coefficient_le w s hw0 hs hA hq m hm0 (hinv m hm0)
  have ht := tsum_le_tsum hpoint hb (hδ.add (hc.mul_left A))
  rw [hδ.tsum_add (hc.mul_left A),tsum_mul_left,hid] at ht
  rw [(hasSum_ite_eq (0:ℕ) (1:ℝ)).tsum_eq] at ht
  change horizonOutCoefficientNorm W s q ≤
    1+A*(horizonOutCoefficientMass W q*horizonOutCoefficientNorm W s q) at ht
  nlinarith

theorem horizon_out_norm_contraction_bound {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)-2*s ≠ 0) {A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1)
    (hinv : ∀ m : ℕ, 0 < m → ‖((m:ℂ)*((m:ℂ)-2*s))⁻¹‖ ≤ A)
    (hsmall : A*horizonOutCoefficientMass W q ≤ 1/2) :
    horizonOutCoefficientNorm W s q ≤ 2 ∧
      horizonOutCoefficientNorm W s q-1 ≤ 2*A*horizonOutCoefficientMass W q := by
  have hc := horizon_out_norm_contraction_inequality hW hW0 s hs hA hq hq1 hinv
  have hS : 0 ≤ horizonOutCoefficientNorm W s q := tsum_nonneg (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hq j))
  have hB : 0 ≤ horizonOutCoefficientMass W q := tsum_nonneg (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hq j))
  have hm := mul_nonneg hS (sub_nonneg.mpr hsmall)
  have htwo : horizonOutCoefficientNorm W s q ≤ 2 := by nlinarith
  refine ⟨htwo,?_⟩
  have hh := mul_le_mul_of_nonneg_left htwo (mul_nonneg hA hB)
  nlinarith

/-- Every frequency inverse estimate in the contraction is discharged on
the explicit common circles. The remaining input is the actual analytic
potential, not its asserted OUT/WKB bound. -/
theorem horizon_out_circle_coefficient_bound {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0)
    {s : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hlarge : 8*horizonOutCoefficientMass W q ≤ ‖s‖) :
    horizonOutCoefficientNorm W s q ≤ 2 ∧
      horizonOutCoefficientNorm W s q-1 ≤ 8*horizonOutCoefficientMass W q/‖s‖ := by
  have hsn : 0 < ‖s‖ := by rw [hs]; positivity
  have hsmall : (4/‖s‖)*horizonOutCoefficientMass W q ≤ 1/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hsn).mpr
    linarith
  obtain ⟨hS,hb⟩ := horizon_out_norm_contraction_bound hW hW0 s
    (fun m _ => horizon_out_circle_nonresonant n hs m)
    (by positivity : 0 ≤ 4/‖s‖) hq hq1
    (fun m hm => horizon_out_circle_denominator_inverse n hs m hm) hsmall
  refine ⟨hS,?_⟩
  convert hb using 1
  ring

/-- The actual convergent OUT envelope has its uniform inverse-frequency
bound throughout each fixed smaller physical spatial disk. -/
theorem horizon_out_circle_series_error {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0)
    {s z : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8) (hz : ‖z‖ < 1)
    (hlarge : 8*horizonOutCoefficientMass W ‖z‖ ≤ ‖s‖) :
    ‖physicalFrobeniusSum (physicalTaylorCoeff W) (-s) z-1‖ ≤
      8*horizonOutCoefficientMass W ‖z‖/‖s‖ := by
  let b := physicalFrobeniusCoeff (physicalTaylorCoeff W) (-s)
  have hN : Summable (fun m => ‖b m*z^m‖) := by
    simpa only [pow_zero,one_mul,norm_mul,norm_pow] using
      horizon_out_weighted_coefficients_summable hW s (norm_nonneg z) hz 0
  have hsplit : (∑' m, ‖b m*z^m‖) = 1+∑' m, ‖b (m+1)*z^(m+1)‖ := by
    simpa only [b,physical_frobenius_unit,pow_zero,mul_one,norm_one] using hN.tsum_eq_zero_add
  have hS : horizonOutCoefficientNorm W s ‖z‖ = ∑' m, ‖b m*z^m‖ := by
    unfold horizonOutCoefficientNorm
    apply tsum_congr
    intro m
    simp only [norm_mul,norm_pow,b]
  have hb := (horizon_out_circle_coefficient_bound hW hW0 n hs (norm_nonneg z) hz hlarge).2
  calc
    _ = ‖∑' m, b (m+1)*z^(m+1)‖ := by
      rw [physicalFrobeniusSum,hN.of_norm.tsum_eq_zero_add]
      simp only [b,physical_frobenius_unit,pow_zero,mul_one,add_sub_cancel_left]
    _ ≤ ∑' m, ‖b (m+1)*z^(m+1)‖ :=
      norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hN)
    _ = horizonOutCoefficientNorm W s ‖z‖-1 := by rw [hS,hsplit]; ring
    _ ≤ _ := hb

theorem horizon_out_coefficient_mass_mono {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1))
    {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr1 : r < 1) :
    horizonOutCoefficientMass W q ≤ horizonOutCoefficientMass W r := by
  apply tsum_le_tsum _ (horizon_out_potential_coefficients_summable hW hq (hqr.trans_lt hr1))
    (horizon_out_potential_coefficients_summable hW (hq.trans hqr) hr1)
  intro j
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqr j) (norm_nonneg _)

theorem horizon_out_sum_analytic {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (s : ℂ) :
    AnalyticOnNhd ℂ (physicalFrobeniusSum (physicalTaylorCoeff W) (-s)) (Metric.ball 0 1) := by
  have he : physicalFrobeniusEulerSum (physicalTaylorCoeff W) (-s) 0 =
      physicalFrobeniusSum (physicalTaylorCoeff W) (-s) := by
    funext z
    simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]
  rw [←he]
  exact physical_frobenius_euler_analytic_unit_disk hW (-s) 0

/-- A buffered spatial Cauchy disk differentiates the proved OUT error.
This uses a genuine complex disk, not an error bound restricted to real X. -/
theorem horizon_out_circle_derivative_bound {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hW0 : W 0 = 0)
    {s z : ℂ} (n : ℕ) (hs : ‖s‖ = (n:ℝ)/2+1/8)
    {r : ℝ} (hr : 0 < r) (hbuffer : ‖z‖+2*r < 1)
    (hlarge : 8*horizonOutCoefficientMass W (‖z‖+2*r) ≤ ‖s‖) :
    ‖deriv (physicalFrobeniusSum (physicalTaylorCoeff W) (-s)) z‖ ≤
      (8*horizonOutCoefficientMass W (‖z‖+2*r)/‖s‖)/r := by
  have hsn : 0 < ‖s‖ := by rw [hs]; positivity
  have hnorm (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall z (2*r)) : ‖ζ‖ ≤ ‖z‖+2*r := by
    have hh := norm_add_le (ζ-z) z
    rw [sub_add_cancel] at hh
    have hd := Metric.mem_closedBall.mp hζ
    rw [dist_eq_norm] at hd
    linarith
  have hball : Metric.closedBall z (2*r) ⊆ Metric.ball (0:ℂ) 1 := by
    intro ζ hζ
    simpa using (hnorm ζ hζ).trans_lt hbuffer
  have hdiff : DifferentiableOn ℂ
      (fun ζ => physicalFrobeniusSum (physicalTaylorCoeff W) (-s) ζ-1) (Metric.ball 0 1) :=
    (horizon_out_sum_analytic hW s).differentiableOn.sub (differentiableOn_const 1)
  have hb (ζ : ℂ) (hζ : ζ ∈ Metric.closedBall z (2*r)) :
      ‖physicalFrobeniusSum (physicalTaylorCoeff W) (-s) ζ-1‖ ≤
        8*horizonOutCoefficientMass W (‖z‖+2*r)/‖s‖ := by
    have hmono := horizon_out_coefficient_mass_mono hW (norm_nonneg ζ) (hnorm ζ hζ) hbuffer
    have hz1 : ‖ζ‖ < 1 := (hnorm ζ hζ).trans_lt hbuffer
    apply (horizon_out_circle_series_error hW hW0 n hs hz1
      ((mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 8)).trans hlarge)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) hsn.le
  have hc := doubled_disk_derivative_bound hr (Metric.mem_closedBall_self hr.le)
    (hdiff.diffContOnCl_ball hball) hb
  simpa only [deriv_sub_const] using hc

end RWZ
