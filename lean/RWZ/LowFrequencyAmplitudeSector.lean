import RWZ.LowFrequencyAmplitudeReference

namespace RWZ
open Polynomial Finset Filter Metric
open scoped Topology

/-- Explicit closed frequency cone. Its inequalities concern powers of s,
not the unknown physical amplitude. Positive real s and zero lie in it. -/
def lowFrequencyAmplitudeSector (ell : ℕ) (s : ℂ) : Prop :=
  0 ≤ s.re ∧ ∀ j ≤ ell, ‖s^j‖ ≤ 2*(s^j).re

noncomputable def lowFrequencyAmplitudeMajorant (ell : ℕ) (s : ℂ) (r : ℝ) : ℝ :=
  ∑ j ∈ range (ell+1), (lowFrequencyAmplitudePolynomial ell).coeff j*‖s‖^j/r^(ell-j)

theorem low_frequency_amplitude_envelope_finite (ell : ℕ) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    lowFrequencyAmplitudeEnvelope ell s (r:ℂ) =
      ∑ j ∈ range (ell+1), ((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j/(r:ℂ)^(ell-j) := by
  have hr0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  dsimp [lowFrequencyAmplitudeEnvelope,lowFrequencyAmplitudeComplexPolynomial]
  rw [eval_map,eval₂_eq_sum_range,low_frequency_amplitude_polynomial_degree,sum_div]
  apply sum_congr rfl
  intro j hj
  have hjl : j ≤ ell := by have := mem_range.mp hj; omega
  have he : (r:ℂ)^ell = (r:ℂ)^j*(r:ℂ)^(ell-j) := by
    rw [←pow_add,Nat.add_sub_of_le hjl]
  rw [mul_pow,he]
  field_simp [hr0]
  ring

theorem low_frequency_amplitude_majorant_positive (ell : ℕ) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < lowFrequencyAmplitudeMajorant ell s r := by
  have h := single_le_sum (f := fun j =>
    (lowFrequencyAmplitudePolynomial ell).coeff j*‖s‖^j/r^(ell-j)) (fun j (_ : j ∈ range (ell+1)) =>
    div_nonneg (mul_nonneg (low_frequency_amplitude_coeff_nonneg ell j) (show 0 ≤ ‖s‖^j by positivity))
      (pow_pos hr (ell-j)).le) (show 0 ∈ range (ell+1) by simp)
  have hp : 0 < (lowFrequencyAmplitudePolynomial ell).coeff 0 := by
    rw [coeff_zero_eq_eval_zero,low_frequency_amplitude_polynomial_zero]
    exact_mod_cast Nat.doubleFactorial_pos (2*ell-1)
  exact lt_of_lt_of_le (by simpa only [pow_zero,mul_one,Nat.sub_zero] using div_pos hp (pow_pos hr ell)) h

theorem low_frequency_amplitude_envelope_norm (ell : ℕ) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖lowFrequencyAmplitudeEnvelope ell s (r:ℂ)‖ ≤ lowFrequencyAmplitudeMajorant ell s r := by
  rw [low_frequency_amplitude_envelope_finite ell s hr]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (low_frequency_amplitude_coeff_nonneg ell j),
    abs_of_pos hr]

theorem low_frequency_amplitude_envelope_sector_lower (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {r : ℝ} (hr : 0 < r) :
    lowFrequencyAmplitudeMajorant ell s r ≤ 2*(lowFrequencyAmplitudeEnvelope ell s (r:ℂ)).re := by
  rw [low_frequency_amplitude_envelope_finite ell s hr]
  unfold lowFrequencyAmplitudeMajorant
  rw [Complex.re_sum]
  simp only [←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,←Complex.ofReal_pow,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have h := hs.2 j (by have := mem_range.mp hj; omega)
  rw [norm_pow] at h
  have hc := low_frequency_amplitude_coeff_nonneg ell j
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) (pow_pos hr _).le).trans_eq (by ring)

theorem low_frequency_amplitude_envelope_ne_zero (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {r : ℝ} (hr : 0 < r) :
    lowFrequencyAmplitudeEnvelope ell s (r:ℂ) ≠ 0 := by
  have hp := low_frequency_amplitude_majorant_positive ell s hr
  have hl := low_frequency_amplitude_envelope_sector_lower ell hs hr
  intro he
  rw [he,Complex.zero_re,mul_zero] at hl
  linarith

theorem low_frequency_amplitude_sector_positive_real (ell : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    lowFrequencyAmplitudeSector ell (s:ℂ) := by
  refine ⟨by simpa using hs, ?_⟩
  intro j hj
  rw [←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hs j),Complex.ofReal_re]
  linarith [pow_nonneg hs j]

theorem low_frequency_amplitude_majorant_antitone (ell : ℕ) (s : ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    lowFrequencyAmplitudeMajorant ell s R ≤ lowFrequencyAmplitudeMajorant ell s r := by
  apply sum_le_sum
  intro j hj
  exact div_le_div_of_nonneg_left
    (mul_nonneg (low_frequency_amplitude_coeff_nonneg ell j) (by positivity))
    (pow_pos hr _) (pow_le_pow_left₀ hr.le hrR _)

/-- Uniform complex-sector ratio bound; no inverse power of |s|. -/
theorem low_frequency_amplitude_envelope_ratio (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ‖lowFrequencyAmplitudeEnvelope ell s (R:ℂ)/lowFrequencyAmplitudeEnvelope ell s (r:ℂ)‖ ≤ 2 := by
  rw [norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (low_frequency_amplitude_envelope_ne_zero ell hs hr))).mpr
  calc
    _ ≤ lowFrequencyAmplitudeMajorant ell s R := low_frequency_amplitude_envelope_norm ell s (hr.trans_le hrR)
    _ ≤ lowFrequencyAmplitudeMajorant ell s r := low_frequency_amplitude_majorant_antitone ell s hr hrR
    _ ≤ 2*(lowFrequencyAmplitudeEnvelope ell s (r:ℂ)).re := low_frequency_amplitude_envelope_sector_lower ell hs hr
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)

theorem low_frequency_amplitude_reference_ne_zero (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) : lowFrequencyAmplitudeReference ell s X ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (low_frequency_amplitude_envelope_ne_zero ell hs
    (lt_trans zero_lt_one (exterior_rho_gt_one X)))

/-- The closed cone contains a full complex neighborhood of +1; it is not
just a positive-real-axis filter. Homogeneity supplies its small-frequency wedge. -/
theorem low_frequency_amplitude_sector_nhds_one (ell : ℕ) :
    ∀ᶠ s : ℂ in 𝓝 1, lowFrequencyAmplitudeSector ell s := by
  have hp : ∀ᶠ s : ℂ in 𝓝 1, 0 ≤ s.re :=
    (Complex.continuous_re.tendsto 1).eventually (eventually_ge_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))
  have hq : ∀ᶠ s : ℂ in 𝓝 1, ∀ j ∈ range (ell+1), ‖s^j‖ ≤ 2*(s^j).re := by
    rw [eventually_all_finset]
    intro j hj
    have hc : Continuous (fun s : ℂ => 2*(s^j).re-‖s^j‖) := by fun_prop
    have h := hc.continuousAt.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<2*((1:ℂ)^j).re-‖(1:ℂ)^j‖))
    filter_upwards [h] with s hs
    linarith
  filter_upwards [hp,hq] with s hs hsq
  exact ⟨hs,fun j hj => hsq j (mem_range.mpr (by omega))⟩

theorem low_frequency_amplitude_reference_ratio (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {X Y : ℝ} (hXY : X ≤ Y) :
    ‖lowFrequencyAmplitudeReference ell s Y/lowFrequencyAmplitudeReference ell s X‖ ≤ 2 := by
  have hr := lt_trans zero_lt_one (exterior_rho_gt_one X)
  have hm := static_infinity_rho_monotone hXY
  have he : Real.exp ((-s*(Y:ℂ)).re-(-s*(X:ℂ)).re) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [hs.1]
  have h := low_frequency_amplitude_envelope_ratio ell hs hr hm
  calc
    _ = Real.exp ((-s*(Y:ℂ)).re-(-s*(X:ℂ)).re)*
        ‖lowFrequencyAmplitudeEnvelope ell s (exteriorRho Y:ℂ)/
          lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ)‖ := by
      simp only [lowFrequencyAmplitudeReference,norm_div,norm_mul,Complex.norm_exp,Real.exp_sub]
      ring
    _ ≤ 1*2 := mul_le_mul he h (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

theorem low_frequency_amplitude_sector_scale (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {t : ℝ} (ht : 0 ≤ t) :
    lowFrequencyAmplitudeSector ell ((t:ℂ)*s) := by
  refine ⟨?_,?_⟩
  · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_nonneg ht hs.1
  · intro j hj
    rw [mul_pow,←Complex.ofReal_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ht j)]
    have hb := mul_le_mul_of_nonneg_left (hs.2 j hj) (pow_nonneg ht j)
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_left_comm] using hb

theorem low_frequency_amplitude_sector_re_pos {ell : ℕ} (hell : 1 ≤ ell) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (hs0 : s ≠ 0) : 0 < s.re := by
  have h := hs.2 1 hell
  rw [pow_one] at h
  have hn := norm_pos_iff.mpr hs0
  linarith

end RWZ



