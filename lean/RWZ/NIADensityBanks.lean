import RWZ.NIADensityCanonical

namespace RWZ
open Real Complex Set Filter GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- Actual bank conjugacy transported from the genuine two-row seed to
EVERY finite real X by the actual real-potential propagator. -/
theorem nia_density_up_state_conjugate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ= -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    ContinuedUP.state p ell (-σ) (conj s) X =
      (conj (ContinuedUP.state p ell σ s X).1,conj (ContinuedUP.state p ell σ s X).2) := by
  have he := cut_reality_outgoing_conjugate p ell hell (h:=1) (by norm_num) hσ hs hd 0
  unfold ContinuedUP.state
  rw [he.1,he.2]
  exact nia_density_propagator_conjugate (physical_potential_properties p ell hell).1 s 1 X
    (outgoingJost p ell 1 σ s 0,outgoingPrime p ell 1 σ s 0)

theorem nia_density_real_up_banks (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    ContinuedUP.value p ell (-1) (-(ν:ℂ)) X=conj (ContinuedUP.value p ell 1 (-(ν:ℂ)) X) ∧
    ContinuedUP.first p ell (-1) (-(ν:ℂ)) X=conj (ContinuedUP.first p ell 1 (-(ν:ℂ)) X) := by
  have he := nia_density_up_state_conjugate p ell hell (σ:=1) (s:= -(ν:ℂ)) (Or.inl rfl)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
    (by simpa using (show 0 ≤ (damping ((-ν:ℝ):ℂ) 1).re by rw [RightJost.real_parameter_damping])) X
  simpa only [neg_one_mul,map_neg,Complex.conj_ofReal] using
    And.intro (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Exact actual DOWN-bank pair W, with a sign derived from the literal
paper denominator -2nu and the actual REAL strength qN=Re(i qP). -/
theorem nia_density_pair_W (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    wronskian (ContinuedUP.value p ell 1 (-(ν:ℂ)) X) (ContinuedUP.first p ell 1 (-(ν:ℂ)) X)
      (ContinuedUP.value p ell (-1) (-(ν:ℂ)) X) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) X) =
      2*Complex.I*(ν:ℂ)*(niaStrengthReal p ell ν:ℂ) := by
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd (σ : ℝ) : 0 ≤ (damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hr := ContinuedUP.state_eq_spatial p ell hell (σ:=1) (s:= -(ν:ℂ)) (Or.inl rfl) hs (hd 1) (by norm_num : (0:ℝ)<1)
  have hl := ContinuedUP.state_eq_spatial p ell hell (σ:= -1) (s:= -(ν:ℂ)) (Or.inr rfl) hs (hd (-1)) (by norm_num : (0:ℝ)<1)
  have hc := (wronskianAt_eq_denominator (ContinuedUP.classical p ell hell 1 (-(ν:ℂ)))
    (ContinuedUP.classical p ell hell (-1) (-(ν:ℂ))) X).trans
      (wronskianAt_eq_denominator (ContinuedUP.classical p ell hell 1 (-(ν:ℂ)))
        (ContinuedUP.classical p ell hell (-1) (-(ν:ℂ))) 1).symm
  change wronskian _ (deriv (ContinuedUP.value p ell 1 (-(ν:ℂ))) X) _
    (deriv (ContinuedUP.value p ell (-1) (-(ν:ℂ))) X) =
    wronskian _ (deriv (ContinuedUP.value p ell 1 (-(ν:ℂ))) 1) _
      (deriv (ContinuedUP.value p ell (-1) (-(ν:ℂ))) 1) at hc
  rw [ContinuedUP.value_derivative p ell hell 1 (-(ν:ℂ)),
    ContinuedUP.value_derivative p ell hell (-1) (-(ν:ℂ))] at hc
  change wronskian (ContinuedUP.value p ell 1 (-(ν:ℂ)) X) (ContinuedUP.first p ell 1 (-(ν:ℂ)) X)
    (ContinuedUP.value p ell (-1) (-(ν:ℂ)) X) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) X) =
    wronskian (ContinuedUP.value p ell 1 (-(ν:ℂ)) 1) (ContinuedUP.first p ell 1 (-(ν:ℂ)) 1)
      (ContinuedUP.value p ell (-1) (-(ν:ℂ)) 1) (ContinuedUP.first p ell (-1) (-(ν:ℂ)) 1) at hc
  rw [show ContinuedUP.value p ell 1 (-(ν:ℂ)) 1=RightJost.value p ell 1 (-(ν:ℂ)) 1 from congrArg Prod.fst hr,
    show ContinuedUP.first p ell 1 (-(ν:ℂ)) 1=RightJost.first p ell 1 (-(ν:ℂ)) 1 from congrArg Prod.snd hr,
    show ContinuedUP.value p ell (-1) (-(ν:ℂ)) 1=RightJost.value p ell (-1) (-(ν:ℂ)) 1 from congrArg Prod.fst hl,
    show ContinuedUP.first p ell (-1) (-(ν:ℂ)) 1=RightJost.first p ell (-1) (-(ν:ℂ)) 1 from congrArg Prod.snd hl] at hc
  apply hc.trans
  have hq : RightJost.piaStrength p ell ν= -Complex.I*(niaStrengthReal p ell ν:ℂ) := by
    rw [←cut_strength_i_pia_real p ell hell hν]
    simp [←mul_assoc]
  have he : RightJost.piaPairW p ell ν 1 = (-2*(ν:ℂ))*RightJost.piaStrength p ell ν := by
    unfold RightJost.piaStrength
    field_simp [Complex.ofReal_ne_zero.mpr hν.ne']
  change RightJost.piaPairW p ell ν 1 = _
  rw [he,hq]
  ring

/-- Actual right-minus-left UP jump in BOTH rows at every finite real X.
The positive companion is the SAME actual UP at +nu, transported using the
proved even-frequency physical ODE propagator. -/
theorem nia_density_up_discontinuity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    ContinuedUP.value p ell 1 (-(ν:ℂ)) X-ContinuedUP.value p ell (-1) (-(ν:ℂ)) X =
      Complex.I*(niaStrengthReal p ell ν:ℂ)*ContinuedUP.value p ell 1 (ν:ℂ) X ∧
    ContinuedUP.first p ell 1 (-(ν:ℂ)) X-ContinuedUP.first p ell (-1) (-(ν:ℂ)) X =
      Complex.I*(niaStrengthReal p ell ν:ℂ)*ContinuedUP.first p ell 1 (ν:ℂ) X := by
  have hs : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd (s σ : ℝ) : 0 ≤ (damping (s:ℂ) σ).re := by rw [RightJost.real_parameter_damping]
  have hR := ContinuedUP.seed_eq_spatial p ell hell (σ:=1) (s:= -(ν:ℂ))
    (Or.inl rfl) (neg_ne_zero.mpr hs) (by simpa using hd (-ν) 1)
  have hL := ContinuedUP.seed_eq_spatial p ell hell (σ:= -1) (s:= -(ν:ℂ))
    (Or.inr rfl) (neg_ne_zero.mpr hs) (by simpa using hd (-ν) (-1))
  have hU := ContinuedUP.seed_eq_spatial p ell hell (σ:=1) (s:= (ν:ℂ)) (Or.inl rfl) hs (hd ν 1)
  have hj := cut_strength_real_discontinuity p ell hell hν (by norm_num : (0:ℝ)<1)
  have hv :
      (outgoingJost p ell 1 1 (-(ν:ℂ)) 0,outgoingPrime p ell 1 1 (-(ν:ℂ)) 0)-
        (outgoingJost p ell 1 (-1) (-(ν:ℂ)) 0,outgoingPrime p ell 1 (-1) (-(ν:ℂ)) 0) =
      (Complex.I*(niaStrengthReal p ell ν:ℂ)) •
        (outgoingJost p ell 1 1 (ν:ℂ) 0,outgoingPrime p ell 1 1 (ν:ℂ) 0) := by
    rw [hR,hL,hU]
    apply Prod.ext
    · exact hj.1
    · exact hj.2
  have ht : ContinuedUP.state p ell 1 (-(ν:ℂ)) X-ContinuedUP.state p ell (-1) (-(ν:ℂ)) X =
      (Complex.I*(niaStrengthReal p ell ν:ℂ)) • ContinuedUP.state p ell 1 (ν:ℂ) X := by
    unfold ContinuedUP.state
    rw [←map_sub,hv,map_smul,physical_radial_propagator_even]
  exact ⟨congrArg Prod.fst ht,congrArg Prod.snd ht⟩

end RWZ
