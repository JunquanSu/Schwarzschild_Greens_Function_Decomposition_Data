import RWZ.RightPIAStrengthConvergence

namespace RWZ.RightJost
open Set Filter Complex MeasureTheory
open scoped Topology

/-- The direct kernel has the same bank difference on the positive and
negative imaginary frequency axes. This is a kernel identity, not an
assumed asymptotic. Both spatial arguments are on the right. -/
theorem nia_direct_discontinuity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y : ℝ} (hν : 0<ν) (hX : 0<X) (hY : 0<Y) :
    directSplit p ell 1 (-(ν:ℂ)) X Y-directSplit p ell (-1) (-(ν:ℂ)) X Y =
      directSplit p ell 1 (ν:ℂ) X Y-directSplit p ell (-1) (ν:ℂ) X Y := by
  have hm : 0<min X Y := lt_min hX hY
  have hM : 0<max X Y := lt_max_of_lt_left hX
  have hu := (pia_common_upper_state p ell hell hν hm).1
  have hD := (pia_down_discontinuity p ell hell hν hM).1
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd : -2* -(ν:ℂ)=2*(ν:ℂ) := by ring
  have hsub : value p ell 1 (-(ν:ℂ)) (max X Y)-
      value p ell (-1) (-(ν:ℂ)) (max X Y)=
      -(piaStrength p ell ν*value p ell 1 (ν:ℂ) (max X Y)) := by
    linear_combination -hD
  have hprod : value p ell 1 (ν:ℂ) (min X Y)*value p ell 1 (ν:ℂ) (max X Y)=
      value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y := by
    rcases le_total X Y with h|h
    · simp only [min_eq_left h,max_eq_right h]
    · simp only [min_eq_right h,max_eq_left h];ring
  rw [pia_direct_discontinuity p ell hell hν hX hY]
  calc
    _=value p ell 1 (ν:ℂ) (min X Y)*
        (value p ell 1 (-(ν:ℂ)) (max X Y)-
         value p ell (-1) (-(ν:ℂ)) (max X Y))/(2*(ν:ℂ)) := by
      simp only [directSplit,neg_one_mul,neg_neg,hd]
      rw [←hu]
      ring
    _=piaStrength p ell ν*
        (value p ell 1 (ν:ℂ) (min X Y)*value p ell 1 (ν:ℂ) (max X Y))/(-2*(ν:ℂ)) := by
      rw [hsub]
      field_simp [hn]
      ring
    _=_ := by rw [hprod];ring

noncomputable def niaDirectCutDensity (p : Parity) (ell : ℕ)
    (ν X Y T : ℝ) : ℂ :=
  Complex.exp (-(ν:ℂ)*(T:ℂ))*
    (directSplit p ell 1 (-(ν:ℂ)) X Y-directSplit p ell (-1) (-(ν:ℂ)) X Y)

/-- The lower direct density is the upper direct density at reversed
TIME. No reversal of the retarded inverse or source sign is performed. -/
theorem nia_direct_density_time_reversal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν X Y : ℝ} (hν : 0<ν) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    niaDirectCutDensity p ell ν X Y T=piaCutDensity p ell ν X Y (-T) := by
  unfold niaDirectCutDensity piaCutDensity
  rw [nia_direct_discontinuity p ell hell hν hX hY]
  congr 2
  push_cast
  ring

end RWZ.RightJost
