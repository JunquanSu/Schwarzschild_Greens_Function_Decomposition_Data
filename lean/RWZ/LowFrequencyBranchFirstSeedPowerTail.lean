import RWZ.LowFrequencyBranchFirstSeedCoordinate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter MeasureTheory
open scoped Topology

/-- Ordinary power tail used by the two actual spatial basis fields. -/
theorem ordinary_power_tail (n : ℕ) {T : ℝ} (hT : 0<T) :
    IntegrableOn (fun u : ℝ => 1/u^(n+2)) (Ioi T) ∧
      (∫ u : ℝ in Ioi T,1/u^(n+2))=1/(((n+1:ℕ):ℝ)*T^(n+1)) := by
  have ha : -((n+2:ℕ):ℝ)< -1 := by
    have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg n
    push_cast
    linarith
  have hi := integrableOn_Ioi_rpow_of_lt ha hT
  have he (u : ℝ) (hu : u∈Ioi T) : u^(-((n+2:ℕ):ℝ))=1/u^(n+2) := by
    rw [Real.rpow_neg (hT.trans hu).le,Real.rpow_natCast,one_div]
  refine ⟨hi.congr_fun he measurableSet_Ioi,?_⟩
  have hint : (∫ u : ℝ in Ioi T,u^(-((n+2:ℕ):ℝ)))=∫ u : ℝ in Ioi T,1/u^(n+2) :=
    setIntegral_congr_fun measurableSet_Ioi he
  rw [←hint,integral_Ioi_rpow_of_lt ha hT,
    show -((n+2:ℕ):ℝ)+1 = -((n+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg hT.le,Real.rpow_natCast,neg_div_neg_eq]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

end RWZ.LowFrequencyBranchFirst.SeedBasis
