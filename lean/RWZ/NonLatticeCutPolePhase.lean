import RWZ.NonLatticeCutPoleBase

namespace RWZ.NonLatticeCutPole
open Complex
open scoped ComplexConjugate

noncomputable def cPlus (v : ℝ) : ℂ := Complex.exp (-(2*(Real.pi:ℂ)*I)*(v:ℂ))
noncomputable def cMinus (v : ℝ) : ℂ := Complex.exp ((2*(Real.pi:ℂ)*I)*(v:ℂ))
noncomputable def bankPhase (v σ : ℝ) : ℂ := Complex.exp ((σ:ℂ)*(Real.pi:ℂ)*I*(v:ℂ))
noncomputable def sourceMultiplier (v : ℝ) : ℂ := horizonFloquetMultiplier (frequency v)

theorem actual_source_multiplier (v : ℝ) : sourceMultiplier v=cPlus v := by
  unfold sourceMultiplier horizonFloquetMultiplier frequency cPlus
  congr 1
  ring

theorem phase_coefficients_nonzero (v : ℝ) : cPlus v≠0 ∧ cMinus v≠0 :=
  ⟨Complex.exp_ne_zero _,Complex.exp_ne_zero _⟩

theorem phase_coefficients_conjugate (v : ℝ) : cMinus v=conj (cPlus v) := by
  have h2 : conj (2:ℂ)=(2:ℂ) := by
    apply Complex.ext <;> norm_num
  unfold cPlus cMinus
  rw [←Complex.exp_conj]
  congr 1
  simp [h2]

/-- Algebra-interface countermodel only: the connection constants can
absorb the source/bank phases. No actual RW W-zero is asserted here. -/
theorem free_coefficients_absorb_phase (v : ℝ) :
    cPlus v*bankPhase v 1=sourceMultiplier v*(cMinus v*bankPhase v (-1)) := by
  rw [actual_source_multiplier]
  unfold cPlus cMinus bankPhase
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_one_mul,←Complex.exp_add]
  congr 1
  ring

theorem quarter_is_nonlattice : NonLattice (1/4) := by
  intro n hn
  cases n with
  | zero => norm_num at hn
  | succ n =>
    have h : 0≤(n:ℝ) := Nat.cast_nonneg _
    push_cast at hn
    linarith

theorem quarter_phase_not_one :
    Complex.exp (4*(Real.pi:ℂ)*I*((1/4:ℝ):ℂ))≠1 := by
  rw [show 4*(Real.pi:ℂ)*I*((1/4:ℝ):ℂ)=(Real.pi:ℂ)*I by push_cast;ring,
    Complex.exp_pi_mul_I]
  norm_num

/-- Thus the listed phase/conjugacy relations alone cannot force the
integer-lattice conclusion. Actual field incidence/energy links remain
necessary and are pursued separately. -/
theorem phase_only_integer_inference_rejected :
    ∃v : ℝ,0<v ∧ NonLattice v ∧ cPlus v≠0 ∧ cMinus v≠0 ∧ cMinus v=conj (cPlus v) ∧
      cPlus v*bankPhase v 1=sourceMultiplier v*(cMinus v*bankPhase v (-1)) ∧
      Complex.exp (4*(Real.pi:ℂ)*I*(v:ℂ))≠1 :=
  ⟨1/4,by norm_num,quarter_is_nonlattice,(phase_coefficients_nonzero _).1,
    (phase_coefficients_nonzero _).2,phase_coefficients_conjugate _,free_coefficients_absorb_phase _,quarter_phase_not_one⟩

end RWZ.NonLatticeCutPole
