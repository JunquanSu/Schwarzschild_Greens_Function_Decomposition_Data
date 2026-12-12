import RWZ.QuadrantMaximumGeometry

namespace RWZ
open Real Complex Set Filter Metric Bornology
open scoped Topology ComplexConjugate

theorem fourth_quadrant_linear_bounds {k : ℂ} (hr : 0≤k.re) (hi : k.im≤0) :
    ‖k‖≤k.re-k.im ∧ k.re-k.im≤Real.sqrt 2*‖k‖ := by
  have hs : ‖k‖^2=k.re^2+k.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hl : 0≤k.re-k.im := sub_nonneg.mpr (hi.trans hr)
  have hp : k.re*k.im≤0 := mul_nonpos_of_nonneg_of_nonpos hr hi
  have hprod : (Real.sqrt 2*‖k‖)^2=2*‖k‖^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  constructor
  · nlinarith only [hs,hl,hp,norm_nonneg k]
  · nlinarith only [hs,hl,sq_nonneg (k.re+k.im),hprod,
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg k)]

theorem fourth_quadrant_linear_real (k : ℂ) : ((1+Complex.I)*k).re=k.re-k.im := by
  simp [Complex.mul_re]

theorem fourth_quadrant_reciprocal_real (k : ℂ) :
    ((1-Complex.I)/k).re=(k.re-k.im)/‖k‖^2 := by
  rw [Complex.div_re,Complex.sq_norm]
  simp only [Complex.sub_re,Complex.one_re,Complex.I_re,sub_zero,
    Complex.sub_im,Complex.one_im,Complex.I_im,zero_sub,
    one_mul,neg_mul,one_mul,Complex.normSq_apply]
  ring

theorem fourth_quadrant_reciprocal_bounds {k : ℂ}
    (hr : 0≤k.re) (hi : k.im≤0) (hk : k≠0) :
    1/‖k‖≤((1-Complex.I)/k).re ∧
      ((1-Complex.I)/k).re≤Real.sqrt 2/‖k‖ := by
  have hn : 0<‖k‖ := norm_pos_iff.mpr hk
  have hl := fourth_quadrant_linear_bounds hr hi
  rw [fourth_quadrant_reciprocal_real]
  constructor
  · calc
      _=‖k‖/‖k‖^2 := by field_simp;ring
      _≤_ := div_le_div_of_nonneg_right hl.1 (sq_nonneg _)
  · calc
      _≤(Real.sqrt 2*‖k‖)/‖k‖^2 := div_le_div_of_nonneg_right hl.2 (sq_nonneg _)
      _=_ := by field_simp;ring

/-- The norm is the largest real part after multiplication by a constant
of norm at most one. No phase of a physical family is fitted. -/
theorem norm_le_of_constant_phases {z : ℂ} {B : ℝ}
    (h : ∀ c : ℂ, ‖c‖≤1 → (c*z).re≤B) : ‖z‖≤B := by
  by_cases hz : z=0
  · simpa only [hz,norm_zero,zero_mul,Complex.zero_re] using h 0 (by norm_num)
  have hn : ‖z‖≠0 := (norm_pos_iff.mpr hz).ne'
  let c : ℂ := conj z/(‖z‖:ℂ)
  have hc : ‖c‖=1 := by
    rw [show c=conj z/(‖z‖:ℂ) from rfl,norm_div,norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hn]
  have he : c*z=(‖z‖:ℂ) := by
    dsimp [c]
    rw [div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm]
    push_cast
    field_simp [hn]
    ring
  have hh := h c hc.le
  rwa [he,Complex.ofReal_re] at hh

end RWZ
