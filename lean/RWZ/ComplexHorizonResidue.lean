import RWZ.ComplexHorizonTail
import RWZ.PhysicalFrobeniusHorizonResidue

namespace RWZ
open Complex Filter Set
open scoped Topology

/-- The actual convergent Frobenius family identifies with the constructed
physical horizon germ for EVERY right-halfplane parameter. The cutoff is
chosen below the actual series radius; no global mass restriction remains. -/
theorem complex_horizon_frobenius_tail_identification (w : ℕ → ℂ) (V : ℝ → ℝ)
    (s : ℂ) (hs : 0 < s.re) (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hw0 : w 0 = 0) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (B : ℝ)
    (hsource : ∀ X < B, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    ∃ M : ℝ, M < B ∧ potentialMass (complexHorizonTailPotential V M) < ‖s‖ ∧
      (∀ X < M, R*‖-Complex.exp (X:ℂ)‖ < 1) ∧
      EqOn (fun X : ℝ => physicalFrobeniusHorizon w s X)
        (complexHorizonIN (complexHorizonTailPotential V M) s) (Iio M) := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨M,hM,hsmall⟩ := complex_horizon_tail_small_before hV hs0 (min B (Real.log R⁻¹))
  have hMB : M < B := lt_of_lt_of_le hM (min_le_left _ _)
  have hdom (X : ℝ) (hX : X < M) : R*Real.exp X < 1 := by
    have he : Real.exp X < R⁻¹ := by
      rw [←Real.exp_log (inv_pos.mpr hR)]
      exact Real.exp_lt_exp.mpr (hX.trans (lt_of_lt_of_le hM (min_le_right _ _)))
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left he hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  refine ⟨M,hMB,hsmall,?_,?_⟩
  · intro X hX
    simpa [Complex.norm_exp] using hdom X hX
  · apply physical_frobenius_horizon_identification w (complexHorizonTailPotential V M) s hs
      (complex_horizon_tail_integrable hV M) (complex_horizon_tail_continuous hVc M)
      hsmall hw0 hC hR hw M hdom
    intro X hX
    rw [complex_horizon_tail_left V hX.le]
    exact hsource X (hX.trans hMB)

/-- Actual negative-lattice residue into a positive physical horizon germ,
for ALL N>0. Its meromorphy and series limit are proved in the imported
Frobenius construction; its physical normalization is proved by the tail
Volterra construction above. -/
theorem complex_horizon_frobenius_tail_residue (w : ℕ → ℂ) (V : ℝ → ℝ)
    (N : ℕ) (hN : 0 < N) (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hw0 : w 0 = 0) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (B : ℝ)
    (hsource : ∀ X < B, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    ∃ M : ℝ, M < B ∧ potentialMass (complexHorizonTailPotential V M) < ‖(N:ℂ)/2‖ ∧
      ∀ X < M,
        MeromorphicAt (fun s => physicalFrobeniusHorizon w s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon w s X)
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue w N*complexHorizonIN
            (complexHorizonTailPotential V M) ((N:ℂ)/2) X)) := by
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  obtain ⟨M,hMB,hsmall,hdom,hid⟩ := complex_horizon_frobenius_tail_identification w V
    ((N:ℂ)/2) hs hV hVc hw0 hC hR hw B hsource
  refine ⟨M,hMB,hsmall,?_⟩
  intro X hX
  refine ⟨physical_frobenius_horizon_meromorphic w N X hw0 hN hC hR hw (hdom X hX),?_⟩
  have hr := physical_frobenius_horizon_residue w N X hw0 hN hC hR hw (hdom X hX)
  have he := hid hX
  dsimp only at he
  rwa [he] at hr

theorem complex_horizon_rw_all_residue_germs (L : ℝ) (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N) :
    ∃ M : ℝ, M < 0 ∧ potentialMass (complexHorizonTailPotential (physicalRW L) M) < ‖(N:ℂ)/2‖ ∧
      ∀ X < M,
        MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalRWCoeff L) s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalRWCoeff L) s X)
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (physicalRWCoeff L) N*complexHorizonIN
            (complexHorizonTailPotential (physicalRW L) M) ((N:ℂ)/2) X)) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  apply complex_horizon_frobenius_tail_residue _ _ N hN (physical_rw_integrable hL)
    (physical_rw_continuous L) (physical_rw_coeff_zero L) hC hR hb 0
  intro X hX
  convert (physical_rw_source_taylor L X hX).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

theorem complex_horizon_z_all_residue_germs (lam : ℝ) (hlam2 : 2 ≤ lam) (N : ℕ) (hN : 0 < N) :
    ∃ M : ℝ, M < 0 ∧ potentialMass (complexHorizonTailPotential (physicalZerilli lam) M) < ‖(N:ℂ)/2‖ ∧
      ∀ X < M,
        MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (physicalZerilliCoeff lam) N*complexHorizonIN
            (complexHorizonTailPotential (physicalZerilli lam) M) ((N:ℂ)/2) X)) := by
  have hlam : 0 < lam := by linarith
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  apply complex_horizon_frobenius_tail_residue _ _ N hN (physical_zerilli_integrable hlam2)
    (physical_zerilli_continuous hlam2) (physical_zerilli_coeff_zero lam) hC hR hb 0
  intro X hX
  convert (physical_zerilli_source_taylor hlam X hX).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

end RWZ
