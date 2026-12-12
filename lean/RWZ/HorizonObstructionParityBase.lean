import RWZ.HorizonObstructionLeaver
import RWZ.ActualBankDarboux

namespace RWZ.HorizonObstructionParity
open Set Filter Complex ExteriorJost
open scoped Topology

/-- Physical state includes the ORDINARY spatial derivative as row two. -/
theorem actual_incoming_state (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) (X : ℝ) :
    ((ContinuedUP.incoming p ell hell s).value X,deriv (ContinuedUP.incoming p ell hell s).value X)=
      canonicalHorizonState (horizonUpperModesExpansion p ell hell) s X := by
  let d := horizonUpperModesExpansion p ell hell
  change (canonicalHorizon d s X,deriv (canonicalHorizon d s) X)=_
  exact Prod.ext rfl (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv

theorem actual_incoming_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2) •
      ((ContinuedUP.incoming p ell hell s).value X,deriv (ContinuedUP.incoming p ell hell s).value X))
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (horizonModeCoefficient p ell N •
        ((ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X,
          deriv (ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X))) := by
  simp only [actual_incoming_state]
  rw [←horizon_upper_modes_coefficient p ell hell N]
  exact canonical_horizon_full_state_residue (horizonUpperModesExpansion p ell hell) N hN X

theorem lattice_damping_zero (N : ℕ) (σ : ℝ) : (damping (-(N:ℂ)/2) σ).re=0 := by
  simp [damping,speed,Complex.mul_re,Complex.div_re]

theorem bank_le_lattice_punctured (N : ℕ) (σ : ℝ) :
    𝓝[rayDampingDomain σ] (-(N:ℂ)/2)≤𝓝[≠] (-(N:ℂ)/2) := by
  apply nhdsWithin_mono
  intro s hs he
  subst s
  change 0<(damping (-(N:ℂ)/2) σ).re at hs
  rw [lattice_damping_zero] at hs
  linarith

theorem bank_lattice_neBot (N : ℕ) : NeBot (𝓝[rayDampingDomain 1] (-(N:ℂ)/2)) :=
  strict_boundary_filter_neBot (Or.inl rfl) (by rw [lattice_damping_zero])

/-- Unit boundary normalization supplies a genuine nonzero physical
companion value without any potential-mass cutoff or nonzero premise. -/
theorem positive_companion_nontrivial (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) :
    ∃ X : ℝ,(ContinuedUP.incoming p ell hell ((N:ℂ)/2)).value X≠0 := by
  let d := horizonUpperModesExpansion p ell hell
  have hs : 0<((N:ℂ)/2).re := by simpa using hN
  have hu := (canonical_horizon_unit_state d ((N:ℂ)/2) hs).1
  obtain ⟨X,hX⟩ := (hu.eventually_ne (by norm_num : (1:ℂ)≠0)).exists
  exact ⟨X,(div_ne_zero_iff.mp hX).1⟩

theorem positive_companion_darboux (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (X : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)+(N:ℂ)/2)*
        (ContinuedUP.incoming .polar ell hell ((N:ℂ)/2)).value X=
      deriv (ContinuedUP.incoming .axial ell hell ((N:ℂ)/2)).value X+
        physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell ((N:ℂ)/2)).value X := by
  have hs : 0<((N:ℂ)/2).re := by simpa using hN
  have hn : (darbouxGamma (multipoleL ell):ℂ)+(N:ℂ)/2≠0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    have hg := special_gamma_positive (multipole_L_bound ell hell)
    linarith
  have h := congrFun (ActualBankDarboux.incoming_UHP ell hell hs) X
  have he := (div_eq_iff hn).mp h
  dsimp [darbouxWave] at he
  linear_combination -he

end RWZ.HorizonObstructionParity
