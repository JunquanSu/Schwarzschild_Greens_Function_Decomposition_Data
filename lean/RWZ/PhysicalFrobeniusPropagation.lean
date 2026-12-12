import RWZ.PhysicalFrobeniusPropagationBoundary

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- Primitive physical expansion data, not a continuation or residue premise.
Both physical constructors below discharge every field. -/
structure PhysicalHorizonExpansion where
  V : ℝ → ℝ
  w : ℕ → ℂ
  C : ℝ
  R : ℝ
  continuous : Continuous V
  zero : w 0 = 0
  C_pos : 0 < C
  R_pos : 0 < R
  bound : ∀ j, ‖w j‖ ≤ C*R^j
  source : ∀ X : ℝ, X < 0 → (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)

noncomputable def horizonExpansionEnd (d : PhysicalHorizonExpansion) : ℝ := min 0 (Real.log d.R⁻¹)
noncomputable def horizonExpansionAnchor (d : PhysicalHorizonExpansion) : ℝ := horizonExpansionEnd d-1

theorem horizon_expansion_domain (d : PhysicalHorizonExpansion) (X : ℝ) (hX : X < horizonExpansionEnd d) :
    d.R*Real.exp X < 1 := by
  have he : Real.exp X < d.R⁻¹ := by
    rw [←Real.exp_log (inv_pos.mpr d.R_pos)]
    exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hX (min_le_right _ _))
  calc
    _ < d.R*d.R⁻¹ := mul_lt_mul_of_pos_left he d.R_pos
    _ = 1 := mul_inv_cancel₀ d.R_pos.ne'

theorem horizon_expansion_source (d : PhysicalHorizonExpansion) (X : ℝ) (hX : X < horizonExpansionEnd d) :
    (∑' j, d.w j*(-Complex.exp (X:ℂ))^j) = (d.V X:ℂ) :=
  d.source X (lt_of_lt_of_le hX (min_le_left _ _))

noncomputable def canonicalHorizonState (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) : RadialState :=
  continuedHorizonState d.V d.w (horizonExpansionAnchor d) s X
noncomputable def canonicalHorizon (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) : ℂ :=
  continuedHorizon d.V d.w (horizonExpansionAnchor d) s X

theorem canonical_horizon_full_state_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2) • canonicalHorizonState d s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue d.w N • canonicalHorizonState d ((N:ℂ)/2) X)) := by
  apply continued_horizon_state_residue d.continuous d.w _ N d.zero hN d.C_pos d.R_pos d.bound
  exact horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)

theorem canonical_horizon_residue (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*canonicalHorizon d s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue d.w N*canonicalHorizon d ((N:ℂ)/2) X)) := by
  apply continued_horizon_residue d.continuous d.w _ N d.zero hN d.C_pos d.R_pos d.bound
  exact horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)

theorem canonical_horizon_meromorphic (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    MeromorphicAt (fun s => canonicalHorizon d s X) (-(N:ℂ)/2) := by
  exact (continued_horizon_meromorphic d.continuous d.w _ N d.zero hN d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d _ (by dsimp [horizonExpansionAnchor]; linarith)) X).1

theorem canonical_horizon_ode (d : PhysicalHorizonExpansion) (s : ℂ) (X : ℝ) :
    HasDerivAt (deriv (canonicalHorizon d s)) ((s^2+(d.V X:ℂ))*canonicalHorizon d s X) X :=
  continued_horizon_second_derivative d.continuous d.w _ s X

theorem canonical_horizon_unit_state (d : PhysicalHorizonExpansion) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun X => canonicalHorizon d s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (canonicalHorizon d s) X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1) := by
  obtain ⟨hs0,hnon⟩ := positive_parameter_nonresonant s hs
  exact continued_horizon_unit_state d.continuous d.w _ (horizonExpansionEnd d)
    (by dsimp [horizonExpansionAnchor]; linarith) s hs0 d.zero hnon d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d) (horizon_expansion_source d)

theorem canonical_horizon_unique (d : PhysicalHorizonExpansion) (s : ℂ) (hs : 0 < s.re)
    {f : ℝ → ℂ} (hf : ∀ X, HasDerivAt f (deriv f X) X)
    (hff : ∀ X, HasDerivAt (deriv f) ((s^2+(d.V X:ℂ))*f X) X)
    (hfu : Tendsto (fun X => f X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1))
    (hfpu : Tendsto (fun X => deriv f X/(s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 1)) :
    f = canonicalHorizon d s :=
  continued_horizon_uhp_unique d.continuous d.w _ (horizonExpansionEnd d)
    (by dsimp [horizonExpansionAnchor]; linarith) s hs d.zero d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d) (horizon_expansion_source d) hf hff hfu hfpu

theorem canonical_horizon_volterra (d : PhysicalHorizonExpansion) (hVi : MeasureTheory.Integrable d.V)
    (s : ℂ) (hs : 0 < s.re) (hsmall : potentialMass d.V < ‖s‖) :
    canonicalHorizon d s = complexHorizonIN d.V s :=
  continued_horizon_eq_volterra d.continuous hVi d.w _ (horizonExpansionEnd d)
    (by dsimp [horizonExpansionAnchor]; linarith) s hs hsmall d.zero d.C_pos d.R_pos d.bound
    (horizon_expansion_domain d) (horizon_expansion_source d)

noncomputable def physicalRWExpansion (L : ℝ) : PhysicalHorizonExpansion := by
  have hx := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  let C := Classical.choose hx
  let R := Classical.choose (Classical.choose_spec hx)
  have hb := Classical.choose_spec (Classical.choose_spec hx)
  refine ⟨physicalRW L,physicalRWCoeff L,C,R,physical_rw_continuous L,
    physical_rw_coeff_zero L,hb.1,hb.2.1,hb.2.2,?_⟩
  intro X hX
  convert (physical_rw_source_taylor L X hX).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

noncomputable def physicalZerilliExpansion (lam : ℝ) (hlam : 2 ≤ lam) : PhysicalHorizonExpansion := by
  have hlam0 : 0 < lam := by linarith
  have hx := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam0 0 (by simp))
  let C := Classical.choose hx
  let R := Classical.choose (Classical.choose_spec hx)
  have hb := Classical.choose_spec (Classical.choose_spec hx)
  refine ⟨physicalZerilli lam,physicalZerilliCoeff lam,C,R,physical_zerilli_continuous hlam,
    physical_zerilli_coeff_zero lam,hb.1,hb.2.1,hb.2.2,?_⟩
  intro X hX
  convert (physical_zerilli_source_taylor hlam0 X hX).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

noncomputable def physicalRWCanonicalHorizon (L : ℝ) : ℂ → ℝ → ℂ := canonicalHorizon (physicalRWExpansion L)
noncomputable def physicalZerilliCanonicalHorizon (lam : ℝ) (hlam : 2 ≤ lam) : ℂ → ℝ → ℂ :=
  canonicalHorizon (physicalZerilliExpansion lam hlam)

theorem physical_rw_global_horizon_residue (L : ℝ) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalRWCanonicalHorizon L s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue (physicalRWCoeff L) N*physicalRWCanonicalHorizon L ((N:ℂ)/2) X)) :=
  canonical_horizon_residue (physicalRWExpansion L) N hN X

theorem physical_zerilli_global_horizon_residue (lam : ℝ) (hlam : 2 ≤ lam) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalZerilliCanonicalHorizon lam hlam s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue (physicalZerilliCoeff lam) N*physicalZerilliCanonicalHorizon lam hlam ((N:ℂ)/2) X)) :=
  canonical_horizon_residue (physicalZerilliExpansion lam hlam) N hN X

end RWZ
