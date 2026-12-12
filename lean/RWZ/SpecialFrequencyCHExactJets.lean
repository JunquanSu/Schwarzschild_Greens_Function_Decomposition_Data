import RWZ.SpecialFrequencyCH
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace RWZ
open Polynomial Filter Set
open scoped Topology
set_option maxHeartbeats 1200000

noncomputable def chExactStep (n : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  C (n:ℚ)*X*P+X^3*P.derivative

noncomputable def chExactPoly (P : Polynomial ℚ) : ℕ → Polynomial ℚ
  | 0 => P
  | n+1 => chExactStep n (chExactPoly P n)

noncomputable def chExactEval (n : ℕ) (P : Polynomial ℚ) (z : ℂ) : ℂ :=
  Complex.exp (-(n:ℂ)*physicalComplexRho z)*P.aeval (physicalComplexRho z)⁻¹

noncomputable def chExactUnit : ℂ := Complex.exp (-1)

theorem ch_exact_rho_zero : physicalComplexRho 0 = 1 := by
  simp [physicalComplexRho,physical_lambert_zero]

theorem ch_exact_unit_ne_zero : chExactUnit ≠ 0 := Complex.exp_ne_zero _

theorem ch_exact_eval_derivative (n : ℕ) (P : Polynomial ℚ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (chExactEval n P) (chExactEval (n+1) (chExactStep n P) z) z := by
  have hr := miracle_rho_derivative hz
  have hn := physical_complex_rho_ne_zero z hz
  have hu := hr.inv hn
  have hp := (P.hasDerivAt_aeval (physicalComplexRho z)⁻¹).comp z hu
  have he := (Complex.hasDerivAt_exp (-(n:ℂ)*physicalComplexRho z)).comp z
    (hr.const_mul (-(n:ℂ)))
  have hd := he.mul hp
  convert hd using 1
  dsimp [chExactEval,chExactStep]
  simp only [map_add,map_mul,map_pow,map_natCast,aeval_C,aeval_X]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show -(n+1:ℂ)*physicalComplexRho z =
    -(n:ℂ)*physicalComplexRho z+(-physicalComplexRho z) by push_cast; ring,
    Complex.exp_add,Complex.exp_neg]
  field_simp [hn,Complex.exp_ne_zero]
  <;> ring

theorem ch_exact_iterated_derivative (P : Polynomial ℚ) (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iteratedDeriv n (chExactEval 0 P) z = chExactEval n (chExactPoly P n) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (chExactEval 0 P) =ᶠ[𝓝 z] chExactEval n (chExactPoly P n) := by
      filter_upwards [(continuous_norm.continuousAt.tendsto).eventually (eventually_lt_nhds hz)] with y hy
      exact ih hy
    rw [he.deriv_eq,(ch_exact_eval_derivative n (chExactPoly P n) hz).deriv]
    rfl

/-- Exact finite coefficient formula for the actual inverse-composed rational
source/seed, obtained from the derivative walk rather than supplied tables. -/
theorem ch_exact_taylor_formula (P : Polynomial ℚ) (n : ℕ) :
    physicalTaylorCoeff (chExactEval 0 P) n =
      (((chExactPoly P n).eval 1:ℚ):ℂ)/(n.factorial:ℂ)*chExactUnit^n := by
  rw [physicalTaylorCoeff,ch_exact_iterated_derivative P n (by simp)]
  rw [chExactEval,ch_exact_rho_zero]
  simp only [mul_one,inv_one]
  rw [show Complex.exp (-(n:ℂ)) = chExactUnit^n by
    rw [chExactUnit,←Complex.exp_nat_mul]
    congr 1
    ring]
  rw [aeval_def,eval₂_at_one]
  have hc (q : ℚ) : algebraMap ℚ ℂ q = (q:ℂ) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
  rw [hc]
  ring

end RWZ
