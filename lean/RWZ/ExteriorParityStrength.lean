import RWZ.ExteriorParity

namespace RWZ
open Set Filter Complex ExteriorJost
open scoped Topology
set_option maxHeartbeats 1800000

theorem exterior_parity_gamma_positive (ell : ℕ) (hell : 2 ≤ ell) : 0 < darbouxGamma (multipoleL ell) := by
  have hL := multipole_L_bound ell hell
  have hLm : 0 < multipoleL ell-2 := by linarith
  unfold darbouxGamma
  exact div_pos (mul_pos (by linarith) hLm) (by norm_num)

theorem exterior_parity_nia_denominator (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : 0 < ν) :
    0 < darbouxGamma (multipoleL ell)+ν := add_pos (exterior_parity_gamma_positive ell hell) hν

theorem exterior_parity_W_action (U γ s f fp g gp : ℂ) :
    wronskian (fp+U*f) ((U^2-γ^2+s^2)*f+U*fp)
      (gp+U*g) ((U^2-γ^2+s^2)*g+U*gp) = (γ^2-s^2)*wronskian f fp g gp := by
  unfold wronskian
  ring

private theorem parity_square_cancel (a b v w : ℂ) (hab : a+b ≠ 0)
    (h : (a+b)^2*v = (a^2-b^2)*w) : v = (a-b)/(a+b)*w := by
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hab).mpr
  apply mul_left_cancel₀ hab
  linear_combination h

/-- Actual DOWN-bank Wronskians give the cut-strength parity law. Only
gamma+nu is cancelled; it is positive for every physical ell and nu>0. -/
theorem exterior_parity_pia_strength (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : 0 < ν) :
    RightJost.piaStrength .polar ell ν =
      (((darbouxGamma (multipoleL ell)-ν)/(darbouxGamma (multipoleL ell)+ν):ℝ):ℂ)*
        RightJost.piaStrength .axial ell ν := by
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) 1
  have hn : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd (σ : ℝ) : 0 ≤ (damping (-(ν:ℂ)) σ).re := by
    simpa only [Complex.ofReal_neg] using (show 0 ≤ (damping ((-ν:ℝ):ℂ) σ).re by
      rw [RightJost.real_parameter_damping])
  have hr := exterior_parity_closed_state ell hell (σ:=1) (Or.inl rfl) (by norm_num : (0:ℝ)<1) hn (hd 1)
  have hl := exterior_parity_closed_state ell hell (σ:= -1) (Or.inr rfl) (by norm_num : (0:ℝ)<1) hn (hd (-1))
  simp only [sub_neg_eq_add,neg_sq] at hr hl
  have hw := exterior_parity_W_action U γ (ν:ℂ)
    (RightJost.value .axial ell 1 (-(ν:ℂ)) 1) (RightJost.first .axial ell 1 (-(ν:ℂ)) 1)
    (RightJost.value .axial ell (-1) (-(ν:ℂ)) 1) (RightJost.first .axial ell (-1) (-(ν:ℂ)) 1)
  rw [←hr.1,←hr.2,←hl.1,←hl.2] at hw
  have hs : (γ+(ν:ℂ))^2*RightJost.piaPairW .polar ell ν 1 =
      (γ^2-(ν:ℂ)^2)*RightJost.piaPairW .axial ell ν 1 := by
    convert hw using 1
    unfold RightJost.piaPairW wronskian
    ring
  have hden : γ+(ν:ℂ) ≠ 0 := by
    change (darbouxGamma (multipoleL ell):ℂ)+(ν:ℂ) ≠ 0
    rw [←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (exterior_parity_nia_denominator ell hell hν).ne'
  have hpair := parity_square_cancel γ (ν:ℂ) _ _ hden hs
  have hcast : (γ-(ν:ℂ))/(γ+(ν:ℂ)) =
      (((darbouxGamma (multipoleL ell)-ν)/(darbouxGamma (multipoleL ell)+ν):ℝ):ℂ) := by
    push_cast
    rfl
  rw [hcast] at hpair
  unfold RightJost.piaStrength
  rw [hpair]
  ring

theorem exterior_parity_nia_strength (ell : ℕ) (hell : 2 ≤ ell) {ν : ℝ} (hν : 0 < ν) :
    niaStrengthReal .polar ell ν =
      (darbouxGamma (multipoleL ell)-ν)/(darbouxGamma (multipoleL ell)+ν)*niaStrengthReal .axial ell ν := by
  unfold niaStrengthReal
  rw [exterior_parity_pia_strength ell hell hν]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,zero_add,one_mul,mul_zero,sub_zero]
  ring

/-- The AS value is obtained from the nondivided bank state and DOWN-bank
Wronskians. No division by gamma-nu or the positive UP value occurs. -/
theorem exterior_parity_nia_AS_zero (ell : ℕ) (hell : 2 ≤ ell) :
    niaStrengthReal .polar ell (darbouxGamma (multipoleL ell)) = 0 := by
  rw [exterior_parity_nia_strength ell hell (exterior_parity_gamma_positive ell hell)]
  simp

end RWZ
