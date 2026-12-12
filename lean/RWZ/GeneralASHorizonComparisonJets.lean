import RWZ.GeneralASHorizonComparisonCoefficients
import RWZ.SpecialFrequencyCHExactJets
import RWZ.GeneralASOutgoingSign

namespace RWZ
open Polynomial Finset

def ghcLQ (ell : ℕ) : ℚ := (ell:ℚ)*((ell:ℚ)+1)

noncomputable def ghcSeedPolynomial (ell : ℕ) : Polynomial ℚ :=
  C ((ghcLQ ell-2)/(ghcLQ ell+1))+C (3/(ghcLQ ell+1))*X

theorem ghc_LQ_cast (ell : ℕ) : (ghcLQ ell:ℂ)=(multipoleL ell:ℂ) := by
  simp [ghcLQ,multipoleL]

theorem ghc_seed_polynomial_actual (ell : ℕ) :
    miracleSeed (multipoleL ell)=chExactEval 0 (ghcSeedPolynomial ell) := by
  funext z
  dsimp [miracleSeed,chExactEval,ghcSeedPolynomial]
  simp only [Nat.cast_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    map_add,map_mul,aeval_C,aeval_X]
  change ((multipoleL ell:ℂ)-2+3/physicalComplexRho z)/((multipoleL ell:ℂ)+1) =
    (((ghcLQ ell-2)/(ghcLQ ell+1):ℚ):ℂ)+((3/(ghcLQ ell+1):ℚ):ℂ)*(physicalComplexRho z)⁻¹
  push_cast
  simp only [ghc_LQ_cast]
  ring

theorem ghc_square_polynomial_actual (ell : ℕ) :
    (fun z => miracleSeed (multipoleL ell) z*miracleSeed (multipoleL ell) z)=
      chExactEval 0 (ghcSeedPolynomial ell*ghcSeedPolynomial ell) := by
  rw [ghc_seed_polynomial_actual]
  funext z
  simp [chExactEval,map_mul]

theorem ghc_actual_ch_jet_formula (ell : ℕ) (hell : 2≤ell) :
    chSelected (multipoleL ell) (removableASIndex ell)=
      -(removableASIndex ell:ℂ)*((multipoleL ell+1:ℝ):ℂ)^2/2*
      (((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell)
        (removableASIndex ell)).eval 1:ℚ):ℂ)/
      ((removableASIndex ell).factorial:ℂ)*chExactUnit^(removableASIndex ell) := by
  have ha : AnalyticAt ℂ (miracleSeed (multipoleL ell)) 0 :=
    miracle_seed_analytic (multipole_L_bound ell hell) 0 (by simp)
  have hj := miracle_jet_mul ha ha (removableASIndex ell)
  simp only [miracle_jet_physical] at hj
  rw [ghc_actual_ch_square (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell),
    (as_actual_index_even ell).neg_one_pow, mul_one,←hj,
    ghc_square_polynomial_actual,ch_exact_taylor_formula]
  ring

theorem ghc_unit_power (N : ℕ) : chExactUnit^N=(Real.exp (N:ℝ):ℂ)⁻¹ := by
  rw [chExactUnit,←Complex.exp_nat_mul]
  rw [show (N:ℂ)*(-1)= -((N:ℝ):ℂ) by push_cast; ring,
    Complex.exp_neg,Complex.ofReal_exp]

noncomputable def ghcActualCH (ell : ℕ) : ℝ :=
  -(removableASIndex ell:ℝ)*(multipoleL ell+1)^2/2*
    (((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell)
      (removableASIndex ell)).eval 1:ℚ):ℝ)/
    ((removableASIndex ell).factorial:ℝ)/Real.exp (removableASIndex ell:ℝ)

/-- Real exact finite inverse-jet evaluator for the ACTUAL selected CH. -/
theorem ghc_actual_ch_real (ell : ℕ) (hell : 2≤ell) :
    chSelected (multipoleL ell) (removableASIndex ell)=(ghcActualCH ell:ℂ) := by
  rw [ghc_actual_ch_jet_formula ell hell,ghc_unit_power]
  dsimp [ghcActualCH]
  push_cast
  ring

end RWZ
