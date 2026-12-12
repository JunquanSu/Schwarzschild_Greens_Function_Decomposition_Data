import RWZ.SpecialFrequencyMiracleConsequence
import RWZ.PhysicalHorizon
import Mathlib.Data.Nat.Choose.Cast

/-!
The actual integer-ell AS dictionary. This new consumer leaves the Miracle
packet and canonical construction untouched. No frequency equality premise
is required by the integer-ell wrappers below.

Self-contained Mathematica Notebook retained within the permitted prefix:
Notebook[{
 Cell["Integer-ell lower-AS index", "Title"],
 Cell["Exact algebra only. Lean separately proves natural integrality and positivity; no finite canonical value is selected.", "Text"],
 Cell[BoxData["ClearAll[ell, index, gamma, check, wrong]; index = 8 Binomial[ell + 2, 4]; gamma = ell (ell + 1) (ell (ell + 1) - 2)/6; check = FullSimplify[index - 2 gamma, Assumptions -> Element[ell, Integers] && ell >= 2]; wrong = (4 Binomial[ell + 2, 4] - 2 gamma) /. ell -> 2; If[check =!= 0 || wrong =!= -4, Abort[]]; {check, index /. ell -> 2, wrong}"], "Input"],
 Cell[BoxData["{0,8,-4}"], "Output"]
}]
-/

namespace RWZ

def removableASIndex (ell : ℕ) : ℕ := 8 * (ell + 2).choose 4

theorem removable_as_index_positive (ell : ℕ) (hell : 2 ≤ ell) :
    0 < removableASIndex ell := by
  exact Nat.mul_pos (by norm_num) (Nat.choose_pos (by omega))

theorem removable_as_index_frequency (ell : ℕ) :
    (removableASIndex ell : ℝ) = 2 * darbouxGamma (multipoleL ell) := by
  rw [removableASIndex, Nat.cast_mul,
    Nat.cast_choose_eq_descPochhammer_div ℝ (ell + 2) 4]
  norm_num [descPochhammer_succ_eval, descPochhammer_zero, Nat.factorial,
    multipoleL, darbouxGamma]
  ring

theorem removable_integer_ell_obstruction_zero (ell : ℕ) (hell : 2 ≤ ell) :
    physicalFrobeniusResidue (physicalRWCoeff (multipoleL ell)) (removableASIndex ell) = 0 ∧
    physicalSourceResidue (physicalRWCoeff (multipoleL ell)) (removableASIndex ell) = 0 :=
  miracle_actual_rw_obstruction_zero (multipole_L_bound ell hell) _
    (removable_as_index_positive ell hell) (removable_as_index_frequency ell)

theorem removable_integer_ell_lower_as_point (ell : ℕ) :
    -(removableASIndex ell:ℂ)/2 = -(darbouxGamma (multipoleL ell):ℂ) := by
  have h : (removableASIndex ell:ℂ) = 2*(darbouxGamma (multipoleL ell):ℂ) := by
    exact_mod_cast removable_as_index_frequency ell
  rw [h]
  ring

theorem removable_ell_two_index : removableASIndex 2 = 8 := by decide

end RWZ
