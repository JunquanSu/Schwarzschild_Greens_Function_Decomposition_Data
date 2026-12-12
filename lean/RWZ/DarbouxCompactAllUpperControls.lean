import RWZ.DarbouxCompactAllUpperIdentity

/-! Mathematical positive and hostile controls. The actual polar inverse at
positive gamma cannot be replaced by the field's assigned zero quotient. -/
namespace RWZ.DarbouxCompactAllUpper
open PhysicalCompactInverse

/-- The actual source equation rules out an identically zero inverse. -/
theorem physical_inverse_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : 0<s.re) {f : ℝ → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (X : ℝ) (hfx : f X≠0) :
    physicalAction p ell hell s hs f≠0 := by
  intro he
  have ht := (physical_inverse p ell hell s hs hf hfc).2.2 X
  rw [he] at ht
  simp at ht
  exact hfx ht.symm

/-- An unguarded divided formula is FALSE at the actual positive AS root. -/
theorem gamma_division_rejected (ell : ℕ) (hell : 2≤ell)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (X : ℝ) (hfx : f X≠0) :
    let s : ℂ := darbouxGamma (multipoleL ell)
    let hs : 0<s.re := by simpa using gamma_positive (multipole_L_bound ell hell)
    physicalAction .polar ell hell s hs f≠fun x =>
      rawContact (multipoleL ell) f
        (physicalAction .axial ell hell s hs
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) x/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) := by
  simp only [sub_self,div_zero]
  exact physical_inverse_nonzero .polar ell hell _ _ hf.continuous hfc X hfx

/-- The wrong -Id and missing-Id numerators have explicit residuals. -/
theorem gamma_wrong_Id_residual (ell : ℕ) (hell : 2≤ell)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (X : ℝ) :
    let s : ℂ := darbouxGamma (multipoleL ell)
    let hs : 0<s.re := by simpa using gamma_positive (multipole_L_bound ell hell)
    let g := physicalAction .axial ell hell s hs
      (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)
    darbouxWave (physicalDarbouxU (multipoleL ell)) g X-f X= -2*f X ∧
    darbouxWave (physicalDarbouxU (multipoleL ell)) g X= -f X := by
  have ht := physical_gamma_crossmultiplied ell hell hf hfc X
  constructor <;> linear_combination ht

/-- The two roots are distinct and the negative root is outside Re(s)>0. -/
theorem negative_gamma_outside {L : ℝ} (hL : 6≤L) :
    ¬0<(-(darbouxGamma L:ℂ)).re := by
  simp only [Complex.neg_re,Complex.ofReal_re]
  linarith [gamma_positive hL]

/-- Explicit ell2 coefficient, detecting the unnormalised raw-Xi mutation. -/
theorem ell2_unit_coefficient (X : ℝ) :
    normalizedXi (multipoleL 2) X=(specialXi (multipoleL 2) X:ℂ)/4 := by
  norm_num [normalizedXi,multipoleL]

end RWZ.DarbouxCompactAllUpper
