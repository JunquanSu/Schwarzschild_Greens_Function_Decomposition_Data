import RWZ.ComplexHorizonResidueState

namespace RWZ
open Complex Filter Set
open scoped Topology

/-- ONE physical horizon patch works for ALL resonances N>=1. The
auxiliary cutoff and spatial endpoint are independent of N. No cutoff is
used outside the halfline on which its potential is exactly the physical V. -/
theorem complex_horizon_fixed_patch_residues (w : ℕ → ℂ) (V : ℝ → ℝ)
    (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hw0 : w 0 = 0) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (B : ℝ)
    (hsource : ∀ X < B, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    ∃ M : ℝ, M < B ∧ potentialMass (complexHorizonTailPotential V M) < 1/2 ∧
      (∀ X < M, R*‖-Complex.exp (X:ℂ)‖ < 1) ∧
      ∀ N : ℕ, 0 < N → ∀ X < M,
        MeromorphicAt (fun s => physicalFrobeniusHorizon w s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => ((s+(N:ℂ)/2)*physicalFrobeniusHorizon w s X,
          (s+(N:ℂ)/2)*physicalFrobeniusHorizonState w s X))
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue w N*complexHorizonIN
            (complexHorizonTailPotential V M) ((N:ℂ)/2) X,
            physicalSourceResidue w N*deriv (complexHorizonIN
              (complexHorizonTailPotential V M) ((N:ℂ)/2)) X)) := by
  obtain ⟨M,hMB,hsmall,hdom,_⟩ := complex_horizon_frobenius_tail_identification w V
    (1/2) (by norm_num) hV hVc hw0 hC hR hw B hsource
  have hsmallhalf : potentialMass (complexHorizonTailPotential V M) < 1/2 := by
    norm_num at hsmall
    exact hsmall
  refine ⟨M,hMB,hsmallhalf,hdom,?_⟩
  intro N hN
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  have hNnorm : (1/2:ℝ) ≤ ‖(N:ℂ)/2‖ := by
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    simp only [norm_div,Complex.norm_natCast,norm_ofNat]
    linarith
  have hsmallN := hsmallhalf.trans_le hNnorm
  have hdomR (X : ℝ) (hX : X < M) : R*Real.exp X < 1 := by
    simpa [Complex.norm_exp] using hdom X hX
  have hid := physical_frobenius_horizon_identification w (complexHorizonTailPotential V M)
    ((N:ℂ)/2) hs (complex_horizon_tail_integrable hV M)
    (complex_horizon_tail_continuous hVc M) hsmallN hw0 hC hR hw M hdomR
    (fun X hX => by rw [complex_horizon_tail_left V hX.le]; exact hsource X (hX.trans hMB))
  intro X hX
  refine ⟨physical_frobenius_horizon_meromorphic w N X hw0 hN hC hR hw (hdom X hX),?_⟩
  have he := hid hX
  dsimp only at he
  have heq : (fun Y : ℝ => physicalFrobeniusHorizon w ((N:ℂ)/2) Y) =ᶠ[𝓝 X]
      complexHorizonIN (complexHorizonTailPotential V M) ((N:ℂ)/2) := by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact hid hY
  have hder := ((physical_frobenius_horizon_derivative w ((N:ℂ)/2) X
    hC hR hw (hdom X hX)).comp_ofReal).deriv
  have hstate : physicalFrobeniusHorizonState w ((N:ℂ)/2) X =
      deriv (complexHorizonIN (complexHorizonTailPotential V M) ((N:ℂ)/2)) X := by
    rw [←hder]
    exact heq.deriv_eq
  have h0 := physical_frobenius_horizon_residue w N X hw0 hN hC hR hw (hdom X hX)
  have h1 := complex_horizon_frobenius_state_residue w N X hw0 hN hC hR hw (hdom X hX)
  rw [he] at h0
  rw [hstate] at h1
  exact h0.prodMk_nhds h1

noncomputable def complexHorizonPhysicalCoeff (p : Parity) (ell : ℕ) : ℕ → ℂ :=
  match p with
  | .axial => physicalRWCoeff (multipoleL ell)
  | .polar => physicalZerilliCoeff ((multipoleL ell-2)/2)

/-- Actual source data, including its spatial sign, for the TWO physical
parities. None of these Taylor or coefficient bounds is a user premise. -/
theorem complex_horizon_physical_source_data (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    complexHorizonPhysicalCoeff p ell 0 = 0 ∧
      ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
        (∀ j, ‖complexHorizonPhysicalCoeff p ell j‖ ≤ C*R^j) ∧
        ∀ (X : ℝ), X < 0 → (∑' j, complexHorizonPhysicalCoeff p ell j*(-Complex.exp (X:ℂ))^j) =
          (physicalPotential p ell X:ℂ) := by
  cases p with
  | axial =>
    obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW (multipoleL ell))
      (physical_complex_rw_analytic _ 0 (by simp))
    refine ⟨physical_rw_coeff_zero _,C,R,hC,hR,hb,?_⟩
    intro X hX
    change (∑' j, physicalRWCoeff (multipoleL ell) j*(-Complex.exp (X:ℂ))^j) = _
    convert (physical_rw_source_taylor (multipoleL ell) X hX).tsum_eq using 1
    apply tsum_congr
    intro j
    unfold physicalSourceCoeff
    rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
    ring
  | polar =>
    have hlam : 0 < (multipoleL ell-2)/2 := by have hh := multipole_L_bound ell hell; linarith
    obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli ((multipoleL ell-2)/2))
      (physical_complex_zerilli_analytic hlam 0 (by simp))
    refine ⟨physical_zerilli_coeff_zero _,C,R,hC,hR,hb,?_⟩
    intro X hX
    change (∑' j, physicalZerilliCoeff ((multipoleL ell-2)/2) j*(-Complex.exp (X:ℂ))^j) = _
    convert (physical_zerilli_source_taylor hlam X hX).tsum_eq using 1
    apply tsum_congr
    intro j
    unfold physicalSourceCoeff
    rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
    ring

theorem physical_complex_horizon_all_residue_states (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ M : ℝ, M < 0 ∧ potentialMass (complexHorizonTailPotential (physicalPotential p ell) M) < 1/2 ∧
      ∀ N : ℕ, 0 < N → ∀ X < M,
        MeromorphicAt (fun s => physicalFrobeniusHorizon (complexHorizonPhysicalCoeff p ell) s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => ((s+(N:ℂ)/2)*physicalFrobeniusHorizon (complexHorizonPhysicalCoeff p ell) s X,
          (s+(N:ℂ)/2)*physicalFrobeniusHorizonState (complexHorizonPhysicalCoeff p ell) s X))
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (complexHorizonPhysicalCoeff p ell) N*complexHorizonIN
            (complexHorizonTailPotential (physicalPotential p ell) M) ((N:ℂ)/2) X,
            physicalSourceResidue (complexHorizonPhysicalCoeff p ell) N*deriv (complexHorizonIN
              (complexHorizonTailPotential (physicalPotential p ell) M) ((N:ℂ)/2)) X)) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,_⟩
  obtain ⟨hw0,C,R,hC,hR,hb,hsource⟩ := complex_horizon_physical_source_data p ell hell
  obtain ⟨M,hM,hm,_,hres⟩ := complex_horizon_fixed_patch_residues _ _ hi hc hw0 hC hR hb 0 hsource
  exact ⟨M,hM,hm,hres⟩

end RWZ
