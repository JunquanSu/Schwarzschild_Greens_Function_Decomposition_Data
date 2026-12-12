import RWZ.Born

namespace RWZ
open Real MeasureTheory Filter

/-- The constructed sum satisfies the actual Lippmann--Schwinger equation.
Exchange of sum and integral is proved by a summable integral-norm majorant. -/
theorem born_integral_equation {k : ℂ} {V : ℝ → ℝ} (x y : ℝ)
    (hk : 0 ≤ k.im) (hV : Integrable V) (hsmall : potentialMass V < 2*‖k‖) :
    (∑' n, bornTerm V k y n x) = freeKernel k x y +
      ∫ z, freeKernel k x z*(V z:ℂ)*(∑' n, bornTerm V k y n z) := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun z => abs_nonneg _)
  have hR : 0 < 2*‖k‖ := lt_of_le_of_lt hQ hsmall
  let r := potentialMass V/(2*‖k‖)
  let A : ℕ → ℝ := fun n => (1/(2*‖k‖))*r^n
  let F : ℕ → ℝ → ℂ := fun n z => freeKernel k x z*(V z:ℂ)*bornTerm V k y n z
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one hR).mpr hsmall
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A]; positivity
  have hi (n : ℕ) : Integrable (F n) :=
    (born_step_bound hk (hA n) x y hV
      (born_measurable k x hV (born_term_control y hk hV n).1)
      (born_term_control y hk hV n).2).1
  let D := (1/(2*‖k‖))/(2*‖k‖)*Real.exp (-k.im*|x-y|)*potentialMass V
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : Summable (fun n : ℕ => D*r^n) :=
    (hasSum_geometric_of_lt_one hr0 hr1).summable.mul_left D
  have hb (n : ℕ) : (∫ z, ‖F n z‖) ≤ D*r^n := by
    let B := A n/(2*‖k‖)*Real.exp (-k.im*|x-y|)
    have hmaj : Integrable (fun z => B*|V z|) := hV.abs.const_mul B
    calc
      _ ≤ ∫ z, B*|V z| := integral_mono (hi n).norm hmaj
        (fun z => born_integrand_bound hk (hA n) x y z ((born_term_control y hk hV n).2 z))
      _ = B*potentialMass V := integral_const_mul _ _
      _ = _ := by dsimp [A,B,D,r]; ring
  have hsn : Summable (fun n => ∫ z, ‖F n z‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun z => norm_nonneg _)) hb hs
  have hswap := integral_tsum_of_summable_integral_norm hi hsn
  have hseries := (born_series_bound x y hk hV hsmall).1
  calc
    _ = bornTerm V k y 0 x + ∑' n, bornTerm V k y (n+1) x := hseries.tsum_eq_zero_add
    _ = freeKernel k x y + ∑' n, ∫ z, F n z := rfl
    _ = freeKernel k x y + ∫ z, ∑' n, F n z := by rw [hswap]
    _ = _ := by simp only [F,tsum_mul_left]
end RWZ
