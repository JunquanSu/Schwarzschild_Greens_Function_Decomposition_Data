import RWZ.RightPIAStrength

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

theorem pia_direct_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) :
    directSplit p ell 1 (ν:ℂ) X Y-directSplit p ell (-1) (ν:ℂ) X Y =
      piaStrength p ell ν*value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y/(-2*(ν:ℂ)) := by
  have hm : 0 < min X Y := lt_min hX hY
  have hM : 0 < max X Y := lt_max_of_lt_left hX
  have hu := (pia_common_upper_state p ell hell hν hM).1
  have hD := (pia_down_discontinuity p ell hell hν hm).1
  unfold directSplit
  simp only [neg_neg]
  rw [←hu]
  rcases le_total X Y with h|h
  · simp only [min_eq_left h,max_eq_right h] at hD ⊢
    rw [←sub_div,←sub_mul,hD]
  · simp only [min_eq_right h,max_eq_left h] at hD ⊢
    rw [←sub_div,←sub_mul,hD]
    ring

theorem pia_full_common_value (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) :
    fullQuotient p ell hell 1 (ν:ℂ) X Y = fullQuotient p ell hell (-1) (ν:ℂ) X Y := by
  rw [full_physical p ell hell (Or.inl rfl) hν (by rw [real_parameter_damping]) hX hY,
    full_physical p ell hell (Or.inr rfl) hν (by rw [real_parameter_damping]) hX hY]

theorem pia_reflected_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) :
    reflectedSplit p ell hell 1 (ν:ℂ) X Y-reflectedSplit p ell hell (-1) (ν:ℂ) X Y =
      -(piaStrength p ell ν*value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y/(-2*(ν:ℂ))) := by
  have hp := physical_split p ell hell (σ:=1) (s:=(ν:ℂ)) (Or.inl rfl) hν
    (by rw [real_parameter_damping]) hX hY
  have hm := physical_split p ell hell (σ:= -1) (s:=(ν:ℂ)) (Or.inr rfl) hν
    (by rw [real_parameter_damping]) hX hY
  have hd := pia_direct_discontinuity p ell hell hν hX hY
  linear_combination -hp+hm-hd

theorem pia_component_discontinuities_cancel (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) :
    (directSplit p ell 1 (ν:ℂ) X Y-directSplit p ell (-1) (ν:ℂ) X Y)+
      (reflectedSplit p ell hell 1 (ν:ℂ) X Y-reflectedSplit p ell hell (-1) (ν:ℂ) X Y) = 0 := by
  rw [pia_direct_discontinuity p ell hell hν hX hY,
    pia_reflected_discontinuity p ell hell hν hX hY,add_neg_cancel]

end RWZ.RightJost

#print axioms RWZ.RightJost.pia_down_discontinuity
#print axioms RWZ.RightJost.pia_direct_discontinuity
#print axioms RWZ.RightJost.pia_reflected_discontinuity
