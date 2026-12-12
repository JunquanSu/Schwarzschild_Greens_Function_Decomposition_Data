import RWZ.NIAHighFrequencyBankGerms

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

theorem real_bank_scale_norm (σ ν : ℝ) : ‖PhysicalIncidenceProjector.bankScale σ (-(ν:ℂ))‖=1 := by
  by_cases hσ : σ=1
  · simp [PhysicalIncidenceProjector.bankScale,hσ]
  · simp only [PhysicalIncidenceProjector.bankScale,hσ,if_false,norm_neg,norm_pow]
    rw [←Complex.ofReal_neg,real_multiplier_norm]
    norm_num

theorem actual_rw_banks_norm_equal (ell : ℕ) (hell : 2≤ell) {a R : ℝ}
    (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R) :
    ‖PhysicalIncidenceProjector.hatA .axial ell hell a R (-1) (-(R:ℂ))‖=
      ‖PhysicalIncidenceProjector.hatA .axial ell hell a R 1 (-(R:ℂ))‖ := by
  have he := PhysicalIncidenceN1.whole_bank_conjugate ell hell ha hR
    (mem_closedBall_self ha.le (x:= -(R:ℂ)))
  have hn := congrArg norm he
  simp only [PhysicalIncidenceProjector.bankHatA,norm_mul,norm_conj,
    map_neg,Complex.conj_ofReal,real_bank_scale_norm,one_mul] at hn
  exact hn

/-- ALL high real frequencies, BOTH genuine physical bank sequences,
including lattice centers. No nonresonance or denominator input remains.
These are limits of actual Green functions, not assigned raw 0/0 values. -/
theorem actual_rw_high_bank_germs (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ X Y : ℝ,
      Tendsto (fun j => ContinuedUP.green .axial ell hell σ
        (strictApproach σ (-(R:ℂ)) j) X Y) atTop
        (𝓝 (regularBankGreen .axial ell hell 1 R σ (-(R:ℂ)) X Y)) := by
  obtain ⟨ν0,C,hν0,hC,hb⟩ := actual_rw_denominator ell hell
  let R0 := max ν0 (PhysicalIncidenceProjector.threshold .axial ell 1)
  refine ⟨R0,lt_of_lt_of_le hν0 (le_max_left _ _),?_⟩
  intro R hR σ hσ X Y
  have hν : ν0≤R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell 1≤R := (le_max_right _ _).trans hR
  have hp := (hb R hν).2.2
  have ha : PhysicalIncidenceProjector.hatA .axial ell hell 1 R σ (-(R:ℂ))≠0 := by
    rcases hσ with rfl | rfl
    · exact hp
    · intro hz
      have hn := actual_rw_banks_norm_equal ell hell (by norm_num : (0:ℝ)<1) hRj
      rw [hz,norm_zero] at hn
      exact (norm_ne_zero_iff.mpr hp) hn.symm
  exact regular_bank_green_lateral .axial ell hell (by norm_num) hRj hσ ha X Y

end RWZ.NIAHighFrequency
