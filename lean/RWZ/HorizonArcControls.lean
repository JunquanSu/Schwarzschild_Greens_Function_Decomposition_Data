import RWZ.HorizonArcDirect
import RWZ.HorizonArcReflected

namespace RWZ
open Real Filter Finset Set
open scoped Topology

theorem horizon_arc_control_hockey :
    (∑ l ∈ range 4, (l+2).choose 2) = 20 ∧
    ((4+2).choose 3:ℝ) = (4:ℝ)/3*((4+2).choose 2:ℝ) := by
  norm_num [sum_range_succ,Nat.choose]

/-- A primitive one-coefficient potential saturates the quarter-clearance
bound at m=1. It catches both a missing factor four and a wrong binomial. -/
noncomputable def horizonArcControlPotential (m : ℕ) : ℂ := if m=1 then 1 else 0

theorem horizon_arc_control_first_coefficient :
    physicalFrobeniusCoeff horizonArcControlPotential (-(5/8:ℂ)) 1 = -4 := by
  rw [show (1:ℕ)=0+1 by rfl,physical_frobenius_step]
  norm_num [horizonArcControlPotential]

theorem horizon_arc_control_quarter_clearance :
    ‖(1:ℂ)+2*(-(5/8:ℂ))‖ = (1/4:ℝ) := by
  rw [show (1:ℂ)+2*(-(5/8:ℂ)) = -(1/4:ℂ) by ring]
  norm_num [norm_div]

theorem horizon_arc_control_sharp_first_majorant :
    ‖physicalFrobeniusCoeff horizonArcControlPotential (-(5/8:ℂ)) 1‖ =
      ((1+3).choose 3:ℝ) := by
  rw [horizon_arc_control_first_coefficient]
  norm_num

theorem horizon_arc_control_wrong_degree_rejected :
    ¬ ‖physicalFrobeniusCoeff horizonArcControlPotential (-(5/8:ℂ)) 1‖ ≤
      ((1+0).choose 0:ℝ) := by
  rw [horizon_arc_control_first_coefficient]
  norm_num

/-- A full all-index synthetic recovery through the same generic engine. -/
theorem horizon_arc_control_full_majorant (m : ℕ) :
    ‖physicalFrobeniusCoeff horizonArcControlPotential (-(5/8:ℂ)) m‖ ≤
      ((m+3).choose 3:ℝ) := by
  have hw : ∀ j, ‖horizonArcControlPotential j‖ ≤ (1:ℝ)*1^j := by
    intro j
    by_cases hj : j=1 <;> simp [horizonArcControlPotential,hj]
  have hs : ‖-(5/8:ℂ)‖ = goodRadius 1 := by norm_num [norm_div,goodRadius]
  simpa only [one_pow,one_mul] using horizon_arc_circle_majorant horizonArcControlPotential
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1) hw 3 (by norm_num) 1 _ hs m

theorem horizon_arc_control_direct_frequency (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) :
    horizonArcDirectDensity p ell hell j T X Y θ =
      Complex.exp (-Complex.I*horizonArcLowerK j θ*T)*
        horizonDirectSplitK (horizonArcExpansion p ell hell) (horizonArcLowerK j θ) X Y*
          (-Complex.I*horizonArcLowerK j θ) := rfl

/-- Actual Region-II control: d=1<T=2<3=|X|+|Y|, both physical parities. -/
theorem horizon_arc_control_region_II (p : Parity) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonArcDirectDensity p 2 (by norm_num) j 2 (-1) (-2) θ‖) atTop (𝓝 0) := by
  exact horizon_arc_direct_lower_absolute_vanishes p 2 (by norm_num) 2 (-1) (-2)
    (by norm_num) (by norm_num) (by norm_num)

theorem horizon_arc_control_reflected_margin (p : Parity) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftReflectedDensity (horizonArcExpansion p 2 (by norm_num)) j 2 (-1) (-2) θ‖)
      atTop (𝓝 0) :=
  horizon_arc_reflected_upper_absolute_vanishes p 2 (by norm_num) 2 (-1) (-2) (by norm_num)

end RWZ
