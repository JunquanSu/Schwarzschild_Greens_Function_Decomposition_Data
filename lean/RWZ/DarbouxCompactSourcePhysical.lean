import RWZ.DarbouxCompactSourcePair

/-! Whole physical UHP compact-source transfer, no Born cutoff or W premise.
The ordinary frequency factor is the only exceptional-frequency exclusion. -/
namespace RWZ.DarbouxCompactSource
open Set Filter GreenKernel PhysicalCompactInverse ExteriorJost
open scoped Topology

theorem factor_guards {L : ℝ} {s : ℂ} (hC : frequencyFactor L s≠0) :
    (darbouxGamma L:ℂ)+s≠0 ∧ (darbouxGamma L:ℂ)-s≠0 := by
  apply mul_ne_zero_iff.mp
  convert hC using 1
  dsimp [frequencyFactor]; ring

/-- All four actual UHP endpoint unit rows discharge the homogeneous mode
identifications. The frozen Volterra construction has no mass cutoff here. -/
theorem physical_mode_rows (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    (hC : frequencyFactor (multipoleL ell) s≠0) :
    ModeRows (multipoleL ell) s ((darbouxGamma (multipoleL ell):ℂ)+s)
      (physicalIN .axial ell hell s hs) (physicalIN .polar ell hell s hs) ∧
    ModeRows (multipoleL ell) s ((darbouxGamma (multipoleL ell):ℂ)-s)
      (physicalUP .axial ell hell s hs) (physicalUP .polar ell hell s hs) := by
  have hiR := upper_kernel_in_unit hs (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1
  have hiZ := upper_kernel_in_unit hs (physical_potential_properties .polar ell hell).2.1
    (physical_potential_properties .polar ell hell).1
  have huR := upper_kernel_up_unit hs (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1
  have huZ := upper_kernel_up_unit hs (physical_potential_properties .polar ell hell).2.1
    (physical_potential_properties .polar ell hell).1
  have hi := physical_in_state_parity (multipole_L_bound ell hell) s hs
    (physicalIN .axial ell hell s hs) (physicalIN .polar ell hell s hs)
    hiR.1 hiR.2 hiZ.1 hiZ.2
  have hu := physical_up_state_parity (multipole_L_bound ell hell) s hs (factor_guards hC).2
    (physicalUP .axial ell hell s hs) (physicalUP .polar ell hell s hs)
    huR.1 huR.2 huZ.1 huZ.2
  exact ⟨rows_of_normalized (multipole_L_bound ell hell) s _ (factor_guards hC).1 _ _ hi,
    rows_of_normalized (multipole_L_bound ell hell) s _ (factor_guards hC).2 _ _ hu⟩

/-- Actual whole-UHP transfer, with C² and the forced second row derived.
No desired inverse, parity, W, support of Bf or transformed equation is assumed. -/
theorem physical_transfer (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    (hC : (darbouxGamma (multipoleL ell):ℂ)^2-s^2≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let L := multipoleL ell
    let g := physicalAction .axial ell hell s hs (darbouxAdjointWave (physicalDarbouxU L) f)
    ContDiff ℝ 2 (transform L s f g) ∧
      (∀ X, HasDerivAt (deriv (transform L s f g))
        ((s^2+(physicalPotential .polar ell X:ℂ))*transform L s f g X+f X) X) ∧
      physicalAction .polar ell hell s hs f=transform L s f g := by
  have hm := physical_mode_rows ell hell s hs hC
  exact pair_transfer (multipole_L_bound ell hell) s
    (physicalIN .axial ell hell s hs) (physicalUP .axial ell hell s hs)
    (physicalIN .polar ell hell s hs) (physicalUP .polar ell hell s hs)
    (Volt.physical_all_UHP_W_nonzero .axial ell hell hs)
    (Volt.physical_all_UHP_W_nonzero .polar ell hell hs) hC
    ((darbouxGamma (multipoleL ell):ℂ)+s) ((darbouxGamma (multipoleL ell):ℂ)-s)
    hm.1 hm.2 hf hfc

/-- FULL actual physical compact-source Darboux resolvent composition with
PLUS Id/contact. It includes every Re(s)>0 ordinary frequency. -/
theorem physical_operator_identity (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    (hC : (darbouxGamma (multipoleL ell):ℂ)^2-s^2≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    physicalAction .polar ell hell s hs f = fun X =>
      (darbouxWave (physicalDarbouxU (multipoleL ell))
        (physicalAction .axial ell hell s hs
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X+f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) :=
  (physical_transfer ell hell s hs hC hf hfc).2.2

/-- The literal integral-kernel operator identity, including its local f/C.
This is not promoted to an unproved mixed two-variable distribution claim. -/
theorem physical_integral_identity (ell : ℕ) (hell : 2≤ell) (s : ℂ) (hs : 0<s.re)
    (hC : (darbouxGamma (multipoleL ell):ℂ)^2-s^2≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (X : ℝ) :
    (∫ Y, upperPhysicalKernel .polar ell hell s hs X Y*f Y)=
      (deriv (fun Z => ∫ Y, upperPhysicalKernel .axial ell hell s hs Z Y*
        darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f Y) X+
        physicalDarbouxU (multipoleL ell) X*
          (∫ Y, upperPhysicalKernel .axial ell hell s hs X Y*
            darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f Y)+f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) :=
  congrFun (physical_operator_identity ell hell s hs hC hf hfc) X

/-- Admissible closed damping banks on the physical UHP require no W guard;
the actual continued action is the same physical integral. -/
theorem physical_closed_bank_operator_identity (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (s : ℂ) (hs : 0<s.re)
    (hd : 0≤(damping s σ).re) (hC : (darbouxGamma (multipoleL ell):ℂ)^2-s^2≠0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    continuedAction .polar ell hell σ s f = fun X =>
      (darbouxWave (physicalDarbouxU (multipoleL ell))
        (continuedAction .axial ell hell σ s
          (darbouxAdjointWave (physicalDarbouxU (multipoleL ell)) f)) X+f X)/
        ((darbouxGamma (multipoleL ell):ℂ)^2-s^2) := by
  rw [continued_eq_physical .polar ell hell hσ hs hd,
    continued_eq_physical .axial ell hell hσ hs hd]
  exact physical_operator_identity ell hell s hs hC hf hfc

end RWZ.DarbouxCompactSource
