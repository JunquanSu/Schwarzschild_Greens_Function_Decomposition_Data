import RWZ.RightJostConnectionControls

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

theorem real_parameter_damping (ν σ : ℝ) : (damping (ν:ℂ) σ).re = 0 := by
  simp [damping,speed,Complex.mul_re]

theorem pia_common_upper_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X : ℝ} (hν : 0 < ν) (hX : 0 < X) :
    value p ell 1 (ν:ℂ) X = value p ell (-1) (ν:ℂ) X ∧
    first p ell 1 (ν:ℂ) X = first p ell (-1) (ν:ℂ) X := by
  have hp := physical_up_state p ell hell (σ:=1) (s:=(ν:ℂ)) (Or.inl rfl)
    hν (by rw [real_parameter_damping]) hX
  have hm := physical_up_state p ell hell (σ:= -1) (s:=(ν:ℂ)) (Or.inr rfl)
    hν (by rw [real_parameter_damping]) hX
  exact ⟨hp.1.trans hm.1.symm,hp.2.trans hm.2.symm⟩

noncomputable def piaPairW (p : Parity) (ell : ℕ) (ν X : ℝ) : ℂ :=
  RWZ.wronskian (value p ell 1 (-(ν:ℂ)) X) (first p ell 1 (-(ν:ℂ)) X)
    (value p ell (-1) (-(ν:ℂ)) X) (first p ell (-1) (-(ν:ℂ)) X)

noncomputable def piaStrength (p : Parity) (ell : ℕ) (ν : ℝ) : ℂ :=
  piaPairW p ell ν 1/(-2*(ν:ℂ))

theorem pia_pair_W_constant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) :
    piaPairW p ell ν X = piaPairW p ell ν Y := by
  have hn : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd (σ : ℝ) : 0 ≤ (damping (-(ν:ℂ)) σ).re := by
    simpa only [Complex.ofReal_neg] using (show 0 ≤ (damping ((-ν:ℝ):ℂ) σ).re by rw [real_parameter_damping])
  exact local_wronskian_constant
    (fun _ hZ => value_hasDerivAt p ell hell (σ:=1) (Or.inl rfl) hn (hd 1) hZ)
    (fun _ hZ => first_hasDerivAt p ell hell (σ:=1) (Or.inl rfl) hn (hd 1) hZ)
    (fun _ hZ => value_hasDerivAt p ell hell (σ:= -1) (Or.inr rfl) hn (hd (-1)) hZ)
    (fun _ hZ => first_hasDerivAt p ell hell (σ:= -1) (Or.inr rfl) hn (hd (-1)) hZ) hX hY

theorem pia_strength_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X : ℝ} (hν : 0 < ν) (hX : 0 < X) :
    piaStrength p ell ν = piaPairW p ell ν X/(-2*(ν:ℂ)) := by
  unfold piaStrength
  rw [pia_pair_W_constant p ell hell hν (by norm_num : (0:ℝ) < 1) hX]

theorem pia_down_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X : ℝ} (hν : 0 < ν) (hX : 0 < X) :
    value p ell (-1) (-(ν:ℂ)) X-value p ell 1 (-(ν:ℂ)) X =
      piaStrength p ell ν*value p ell 1 (ν:ℂ) X ∧
    first p ell (-1) (-(ν:ℂ)) X-first p ell 1 (-(ν:ℂ)) X =
      piaStrength p ell ν*first p ell 1 (ν:ℂ) X := by
  have hs : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd (σ : ℝ) : 0 ≤ (damping (ν:ℂ) σ).re := by rw [real_parameter_damping]
  have hm := basisW_eq p ell hell (σ:= -1) (s:=(ν:ℂ)) (Or.inr rfl) hs (hd (-1)) hX
  have hp := basisW_eq p ell hell (σ:=1) (s:=(ν:ℂ)) (Or.inl rfl) hs (hd 1) hX
  have hu := pia_common_upper_state p ell hell hν hX
  simp only [basisW,neg_neg] at hm hp
  have hc := cramer_state _ _ _ _
    (value p ell (-1) (-(ν:ℂ)) X) (first p ell (-1) (-(ν:ℂ)) X)
    _ (mul_ne_zero (by norm_num) hs) hm
  rw [←hu.1,←hu.2,hp,div_self (mul_ne_zero (by norm_num) hs),one_mul] at hc
  have hq := pia_strength_at p ell hell hν hX
  change piaStrength p ell ν = RWZ.wronskian
    (value p ell 1 (-(ν:ℂ)) X) (first p ell 1 (-(ν:ℂ)) X)
    (value p ell (-1) (-(ν:ℂ)) X) (first p ell (-1) (-(ν:ℂ)) X)/(-2*(ν:ℂ)) at hq
  rw [←hq] at hc
  constructor
  · linear_combination hc.1
  · linear_combination hc.2

end RWZ.RightJost
