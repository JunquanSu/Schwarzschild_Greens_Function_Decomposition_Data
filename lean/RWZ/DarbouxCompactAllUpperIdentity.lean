import RWZ.DarbouxCompactAllUpperContact

/-! Cross-multiplied FULL actual compact-source identity throughout Re(s)>0.
The exceptional positive root is proved directly, not divided out. -/
namespace RWZ.DarbouxCompactAllUpper
open PhysicalCompactInverse ExteriorJost

/-- The only frequency-factor zero in the physical UHP is +gamma. -/
theorem factor_nonzero_off_gamma {L : ℝ} (hL : 6≤L) {s : ℂ} (hs : 0<s.re)
    (hne : s≠(darbouxGamma L:ℂ)) : (darbouxGamma L:ℂ)^2-s^2≠0 := by
  have hp : (darbouxGamma L:ℂ)+s≠0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    linarith [gamma_positive hL]
  have hm : (darbouxGamma L:ℂ)-s≠0 := sub_ne_zero.mpr hne.symm
  have he : (darbouxGamma L:ℂ)^2-s^2=((darbouxGamma L:ℂ)+s)*((darbouxGamma L:ℂ)-s) := by ring
  rw [he]
  exact mul_ne_zero hp hm

/-- Actual operator identity INCLUDING s=+gamma. Only the genuine C_c²
source hypotheses and the physical UHP domain remain in the final type. -/
theorem physical_crossmultiplied_identity (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : 0<s.re) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (fun X => ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      physicalAction .polar ell hell s hs f X)=
    rawContact (multipoleL ell) f
      (physicalAction .axial ell hell s hs
        (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) := by
  by_cases he : s=(darbouxGamma (multipoleL ell):ℂ)
  · subst s
    rw [gamma_contact_zero ell hell hf hfc]
    funext X
    simp
  · have hc := factor_nonzero_off_gamma (multipole_L_bound ell hell) hs he
    have ht := DarbouxCompactSource.physical_operator_identity ell hell s hs hc hf hfc
    funext X
    rw [congrFun ht X]
    dsimp [rawContact]
    field_simp

/-- The zero-factor identity is exact contact cancellation, not R_Z=0. -/
theorem physical_gamma_crossmultiplied (ell : ℕ) (hell : 2≤ell)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (X : ℝ) :
    let s : ℂ := darbouxGamma (multipoleL ell)
    let hs : 0<s.re := by simpa using gamma_positive (multipole_L_bound ell hell)
    darbouxWave (physicalDarbouxU (multipoleL ell))
      (physicalAction .axial ell hell s hs
        (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X+f X=0 :=
  congrFun (gamma_contact_zero ell hell hf hfc) X

/-- Both admissible actual closed banks on Re(s)>0, including their real
positive gamma endpoint. No C or W guard and no lower-AS extension. -/
theorem closed_bank_crossmultiplied_identity (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (s : ℂ) (hs : 0<s.re)
    (hd : 0≤(damping s σ).re) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    (fun X => ((darbouxGamma (multipoleL ell):ℂ)^2-s^2)*
      continuedAction .polar ell hell σ s f X)=
    rawContact (multipoleL ell) f
      (continuedAction .axial ell hell σ s
        (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) := by
  rw [continued_eq_physical .polar ell hell hσ hs hd,
    continued_eq_physical .axial ell hell hσ hs hd]
  exact physical_crossmultiplied_identity ell hell s hs hf hfc

end RWZ.DarbouxCompactAllUpper
