import RWZ.HorizonStateBoundsProduct
import RWZ.Jordan

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The multiplier imaginary part alone gives the sharp sine lower bound,
for every complex frequency, independently of its imaginary displacement. -/
theorem horizon_disk_bounds_multiplier_sine (s : ℂ) :
    2*|Real.sin (2*Real.pi*s.re)| ≤
      ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ := by
  have he : 2 ≤ Real.exp (-2*Real.pi*s.im)+Real.exp (2*Real.pi*s.im) := by
    have h1 := Real.add_one_le_exp (-2*Real.pi*s.im)
    have h2 := Real.add_one_le_exp (2*Real.pi*s.im)
    linarith
  have hi : (horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)).im =
      (Real.exp (-2*Real.pi*s.im)+Real.exp (2*Real.pi*s.im))*Real.sin (2*Real.pi*s.re) := by
    simp [horizonFloquetMultiplier,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring
  have hn := Complex.abs_im_le_norm (horizonFloquetMultiplier s-horizonFloquetMultiplier (-s))
  rw [hi,abs_mul,abs_of_pos (by positivity : 0 < Real.exp (-2*Real.pi*s.im)+Real.exp (2*Real.pi*s.im))] at hn
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans hn

theorem horizon_disk_bounds_sine_nonresonant (s : ℂ)
    (hs : Real.sin (2*Real.pi*s.re) ≠ 0) :
    s ≠ 0 ∧ HorizonNonresonant s ∧ HorizonNonresonant (-s) := by
  have hnon (t : ℂ) (ht : Real.sin (2*Real.pi*t.re) ≠ 0) : HorizonNonresonant t := by
    intro m hm he
    have hr := congrArg Complex.re he
    simp [Complex.add_re,Complex.mul_re] at hr
    have hx : 2*Real.pi*t.re = -((m:ℝ)*Real.pi) := by linear_combination Real.pi*hr
    apply ht
    rw [hx,Real.sin_neg,Real.sin_nat_mul_pi,neg_zero]
  refine ⟨?_,hnon s hs,hnon (-s) ?_⟩
  · intro he; simp [he] at hs
  · simpa only [Complex.neg_re,mul_neg,Real.sin_neg,neg_ne_zero] using hs

/-- A real cell strictly inside one half-integer spacing; endpoints are
included. Chord bounds give an explicit common sine floor 1/4. -/
theorem horizon_disk_bounds_cell_sine (n : ℕ) (x : ℝ)
    (hx : (1/16:ℝ) ≤ x) (hx' : x ≤ 7/16) :
    (1/4:ℝ) ≤ |Real.sin (2*Real.pi*(-((n:ℝ)/2+x)))| := by
  have htheta0 : 0 ≤ 2*Real.pi*x := by positivity
  have hthetap : 2*Real.pi*x ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hs : (1/4:ℝ) ≤ Real.sin (2*Real.pi*x) := by
    by_cases hhalf : 2*Real.pi*x ≤ Real.pi/2
    · have hh := sine_chord_left (2*Real.pi*x) htheta0 hhalf
      have hid : (2/Real.pi)*(2*Real.pi*x) = 4*x := by field_simp; ring
      rw [hid] at hh
      linarith
    · have hh := sine_chord_right (2*Real.pi*x) (le_of_not_ge hhalf) hthetap
      have hid : (2/Real.pi)*(Real.pi-2*Real.pi*x) = 2-4*x := by field_simp; ring
      rw [hid] at hh
      linarith
  have he : 2*Real.pi*(-((n:ℝ)/2+x)) = -(2*Real.pi*x+(n:ℝ)*Real.pi) := by ring
  rw [he,Real.sin_neg,abs_neg,Real.sin_add_nat_mul_pi,abs_mul]
  have hsign : |(-1:ℝ)^n| = 1 := by rw [abs_pow]; norm_num
  rw [hsign,one_mul,abs_of_nonneg (by linarith : 0 ≤ Real.sin (2*Real.pi*x))]
  exact hs

theorem horizon_disk_bounds_cell_gap (n : ℕ) (s : ℂ) (x : ℝ)
    (hx : (1/16:ℝ) ≤ x) (hx' : x ≤ 7/16) (hre : s.re = -((n:ℝ)/2+x)) :
    (1/2:ℝ) ≤ ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ := by
  have hsin := horizon_disk_bounds_cell_sine n x hx hx'
  rw [←hre] at hsin
  exact (by linarith : (1/2:ℝ) ≤ 2*|Real.sin (2*Real.pi*s.re)|).trans
    (horizon_disk_bounds_multiplier_sine s)

end RWZ
