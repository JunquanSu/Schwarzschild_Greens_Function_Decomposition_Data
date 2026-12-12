import RWZ.CutStrengthRealityBanks

namespace RWZ
open Set Filter MeasureTheory Complex ExteriorJost
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1500000

theorem cut_reality_conjugate_pair_W (f fp : ℂ) :
    conj (wronskian f fp (conj f) (conj fp)) = -wronskian f fp (conj f) (conj fp) := by
  simp [wronskian]

/-- Actual qP, with literal DOWN banks and paper's -2nu denominator,
is purely imaginary. No amplitude or asymptotic bound is assumed. -/
theorem cut_reality_pia_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) :
    conj (RightJost.piaStrength p ell ν) = -RightJost.piaStrength p ell ν := by
  have hb := cut_reality_real_bank_state p ell hell (σ:=1) (s:= -ν) (Or.inl rfl)
    (neg_ne_zero.mpr hν.ne') (by norm_num : (0:ℝ)<1)
  simp only [neg_one_mul,Complex.ofReal_neg] at hb
  unfold RightJost.piaStrength RightJost.piaPairW
  rw [hb.1,hb.2]
  simp only [map_div₀,map_neg,map_mul,map_ofNat,Complex.conj_ofReal]
  rw [cut_reality_conjugate_pair_W]
  ring

theorem cut_reality_pia_real_part_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) : (RightJost.piaStrength p ell ν).re = 0 := by
  have h := congrArg Complex.re (cut_reality_pia_conjugate p ell hell hν)
  simp only [Complex.conj_re,Complex.neg_re] at h
  linarith

/-- Conventional REAL NIA strength: qN=Re(i*qP), with the DOWN-bank
ordering fixed by RightPIAStrength. -/
noncomputable def niaStrengthReal (p : Parity) (ell : ℕ) (ν : ℝ) : ℝ :=
  (Complex.I*RightJost.piaStrength p ell ν).re

theorem cut_strength_i_pia_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) :
    Complex.I*RightJost.piaStrength p ell ν = (niaStrengthReal p ell ν:ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      Complex.ofReal_im,cut_reality_pia_real_part_zero p ell hell hν]

theorem cut_strength_real_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X : ℝ} (hν : 0 < ν) (hX : 0 < X) :
    RightJost.value p ell 1 (-(ν:ℂ)) X-RightJost.value p ell (-1) (-(ν:ℂ)) X =
      Complex.I*(niaStrengthReal p ell ν:ℂ)*RightJost.value p ell 1 (ν:ℂ) X ∧
    RightJost.first p ell 1 (-(ν:ℂ)) X-RightJost.first p ell (-1) (-(ν:ℂ)) X =
      Complex.I*(niaStrengthReal p ell ν:ℂ)*RightJost.first p ell 1 (ν:ℂ) X := by
  have hd := RightJost.pia_down_discontinuity p ell hell hν hX
  have hi : Complex.I*(niaStrengthReal p ell ν:ℂ) = -RightJost.piaStrength p ell ν := by
    rw [←cut_strength_i_pia_real p ell hell hν,←mul_assoc,Complex.I_mul_I,neg_one_mul]
  rw [hi]
  constructor
  · linear_combination -hd.1
  · linear_combination -hd.2

end RWZ
