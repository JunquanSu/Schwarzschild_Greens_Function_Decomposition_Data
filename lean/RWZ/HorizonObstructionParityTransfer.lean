import RWZ.HorizonObstructionParityBase

namespace RWZ.HorizonObstructionParity
open Set Filter Complex ExteriorJost
open scoped Topology

/-- True frequency residue of the actual Darboux identity. The exceptional
factor is retained,so the identity itself remains valid at AS. -/
theorem actual_source_residue_transfer (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) :
    ((darbouxGamma (multipoleL ell):ℂ)-(N:ℂ)/2)*horizonModeCoefficient .polar ell N=
      ((darbouxGamma (multipoleL ell):ℂ)+(N:ℂ)/2)*horizonModeCoefficient .axial ell N := by
  let ν : ℂ := (N:ℂ)/2
  let γ : ℂ := darbouxGamma (multipoleL ell)
  let cR := horizonModeCoefficient .axial ell N
  let cZ := horizonModeCoefficient .polar ell N
  let H (p : Parity) (s : ℂ) (X : ℝ) := (ContinuedUP.incoming p ell hell s).value X
  haveI : NeBot (𝓝[rayDampingDomain 1] (-ν)) := by
    simpa only [ν,neg_div] using bank_lattice_neBot N
  have hrule (X : ℝ) :
      (γ-ν)*(cZ*H .polar ν X)=
        cR*deriv (H .axial ν) X+physicalDarbouxU (multipoleL ell) X*(cR*H .axial ν X) := by
    have hr := (actual_incoming_residue .axial ell hell N hN X).mono_left (bank_le_lattice_punctured N 1)
    have hz := (actual_incoming_residue .polar ell hell N hN X).mono_left (bank_le_lattice_punctured N 1)
    have hr0 : Tendsto (fun s : ℂ => (s+ν)*H .axial s X)
        (𝓝[rayDampingDomain 1] (-ν)) (𝓝 (cR*H .axial ν X)) := by
      simpa only [ν,cR,cZ,H,Function.comp_def,Prod.smul_mk,smul_eq_mul,neg_div] using (continuous_fst.tendsto _).comp hr
    have hr1 : Tendsto (fun s : ℂ => (s+ν)*deriv (H .axial s) X)
        (𝓝[rayDampingDomain 1] (-ν)) (𝓝 (cR*deriv (H .axial ν) X)) := by
      simpa only [ν,cR,H,Function.comp_def,Prod.smul_mk,smul_eq_mul,neg_div] using (continuous_snd.tendsto _).comp hr
    have hz0 : Tendsto (fun s : ℂ => (s+ν)*H .polar s X)
        (𝓝[rayDampingDomain 1] (-ν)) (𝓝 (cZ*H .polar ν X)) := by
      simpa only [ν,cR,cZ,H,Function.comp_def,Prod.smul_mk,smul_eq_mul,neg_div] using (continuous_fst.tendsto _).comp hz
    have ht : Tendsto (fun s : ℂ => γ+s) (𝓝[rayDampingDomain 1] (-ν)) (𝓝 (γ-ν)) := by
      simpa only [sub_eq_add_neg] using
        ((continuous_const.add continuous_id).tendsto (-ν)).mono_left nhdsWithin_le_nhds
    have hl := ht.mul hz0
    have hh := hr1.add (hr0.const_mul (physicalDarbouxU (multipoleL ell) X))
    have heq : (fun s : ℂ => (s+ν)*deriv (H .axial s) X+
        physicalDarbouxU (multipoleL ell) X*((s+ν)*H .axial s X)) =ᶠ[𝓝[rayDampingDomain 1] (-ν)]
        (fun s : ℂ => (γ+s)*((s+ν)*H .polar s X)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have he := ActualBankDarboux.incoming_row ell hell (Or.inl rfl) hs X
      change (γ+s)*H .polar s X=deriv (H .axial s) X+
        physicalDarbouxU (multipoleL ell) X*H .axial s X at he
      linear_combination -(s+ν)*he
    exact tendsto_nhds_unique hl (hh.congr' heq)
  obtain ⟨X,hX⟩ := positive_companion_nontrivial .polar ell hell N hN
  have hd := positive_companion_darboux ell hell N hN X
  have he := hrule X
  change (γ+ν)*H .polar ν X=deriv (H .axial ν) X+
    physicalDarbouxU (multipoleL ell) X*H .axial ν X at hd
  apply mul_right_cancel₀ hX
  change ((γ-ν)*cZ)*H .polar ν X=((γ+ν)*cR)*H .polar ν X
  linear_combination he-cR*hd

/-- The finite non-AS polar lattice has no additional LOCAL obstruction
zeros. This does not imply a nonzero full Green denominator. -/
theorem actual_polar_nonAS_nonzero (ell : ℕ) (hell : 2≤ell) (N : ℕ)
    (hN : 0<N) (hne : N≠removableASIndex ell) : horizonModeCoefficient .polar ell N≠0 := by
  have hr : horizonModeCoefficient .axial ell N≠0 := by
    change physicalSourceResidue (physicalRWCoeff (multipoleL ell)) N≠0
    exact fun hz => hne ((HorizonObstructionLeaver.actual_integer_ell_source_zero_iff ell hell N hN).mp hz)
  have hp : (darbouxGamma (multipoleL ell):ℂ)+(N:ℂ)/2≠0 := by
    intro he
    have h := congrArg Complex.re he
    have hg := special_gamma_positive (multipole_L_bound ell hell)
    have hn : 0<((N:ℂ)/2).re := by simpa using hN
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at h
    linarith
  intro hz
  have h := actual_source_residue_transfer ell hell N hN
  rw [hz,mul_zero] at h
  exact (mul_ne_zero hp hr) h.symm

end RWZ.HorizonObstructionParity
