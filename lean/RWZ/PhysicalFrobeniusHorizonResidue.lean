import RWZ.PhysicalFrobeniusIdentification

namespace RWZ
open Complex Filter Set
open scoped Topology

/-- Source-X horizon residue, including the q=-z parity and the frequency
factor two, for the constructed classical analytic horizon germ. -/
theorem physical_frobenius_horizon_residue (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon w s X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue w N*physicalFrobeniusHorizon w ((N:ℂ)/2) X)) := by
  have hb := physical_frobenius_sum_residue w N hw0 hN hC hR hw hX
  have hp : Tendsto (fun s : ℂ => Complex.exp (s*X)) (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (Complex.exp ((-(N:ℂ)/2)*X))) :=
    (by fun_prop : Continuous (fun s : ℂ => Complex.exp (s*X))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hp.mul hb
  have heuler (s z : ℂ) : physicalFrobeniusEulerSum w s 0 z = physicalFrobeniusSum w s z := by
    simp [physicalFrobeniusEulerSum,physicalFrobeniusSum]
  have he : Complex.exp ((-(N:ℂ)/2)*X)*(-Complex.exp X)^N =
      (-1:ℂ)^N*Complex.exp (((N:ℂ)/2)*X) := by
    rw [show -Complex.exp X = (-1)*Complex.exp X by ring,mul_pow,←Complex.exp_nat_mul]
    calc
      _ = (-1:ℂ)^N*(Complex.exp ((-(N:ℂ)/2)*X)*Complex.exp ((N:ℂ)*X)) := by ring
      _ = _ := by rw [←Complex.exp_add]; congr 2; ring
  convert ht using 1
  · ext s
    rw [physicalFrobeniusHorizon,heuler]
    ring
  · congr 1
    rw [physicalFrobeniusHorizon,heuler,physicalSourceResidue]
    calc
      _ = physicalFrobeniusResidue w N*
          ((-1:ℂ)^N*Complex.exp (((N:ℂ)/2)*X))*physicalFrobeniusSum w ((N:ℂ)/2) (-Complex.exp X) := by ring
      _ = _ := by rw [←he] <;> ring

theorem physical_frobenius_horizon_meromorphic (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusHorizon w s X) (-(N:ℂ)/2) := by
  have h := (physical_frobenius_sum_meromorphic w N hw0 hN hC hR hw hX)
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*X)) (-(N:ℂ)/2) := by fun_prop
  simpa only [physicalFrobeniusHorizon,physicalFrobeniusEulerSum,physicalFrobeniusSum,pow_zero,one_mul]
    using hp.meromorphicAt.mul' h

/-- For all sufficiently large resonances the reflected function in the
source residue formula is the actual already-constructed physical horizon
solution, not a separately named formal series. -/
theorem physical_rw_horizon_residue (L : ℝ) (N : ℕ) (hL : 6 ≤ L) (hN : 0 < N)
    (hlarge : potentialMass (physicalRW L) < ‖(N:ℂ)/2‖) :
    ∃ M : ℝ, ∀ X < M,
      Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalRWCoeff L) s X)
        (𝓝[≠] (-(N:ℂ)/2))
        (𝓝 (physicalSourceResidue (physicalRWCoeff L) N*complexHorizonIN (physicalRW L) ((N:ℂ)/2) X)) := by
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  obtain ⟨M,hM⟩ := physical_rw_frobenius_identification L ((N:ℂ)/2) hL hs hlarge
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  refine ⟨min M (Real.log R⁻¹),?_⟩
  intro X hX
  have hx : R*‖-Complex.exp (X:ℂ)‖ < 1 := by
    have he : Real.exp X < R⁻¹ := by
      rw [←Real.exp_log (inv_pos.mpr hR)]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hX (min_le_right _ _))
    simp only [norm_neg,Complex.norm_exp,Complex.ofReal_re]
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left he hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have hr := physical_frobenius_horizon_residue (physicalRWCoeff L) N X
    (physical_rw_coeff_zero L) hN hC hR hb hx
  have hid := hM (lt_of_lt_of_le hX (min_le_left _ _))
  dsimp only at hid
  rw [hid] at hr
  exact hr

theorem physical_zerilli_horizon_residue (lam : ℝ) (N : ℕ) (hlam2 : 2 ≤ lam) (hN : 0 < N)
    (hlarge : potentialMass (physicalZerilli lam) < ‖(N:ℂ)/2‖) :
    ∃ M : ℝ, ∀ X < M,
      Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
        (𝓝[≠] (-(N:ℂ)/2))
        (𝓝 (physicalSourceResidue (physicalZerilliCoeff lam) N*complexHorizonIN (physicalZerilli lam) ((N:ℂ)/2) X)) := by
  have hlam : 0 < lam := by linarith
  have hs : 0 < ((N:ℂ)/2).re := by simp; exact_mod_cast hN
  obtain ⟨M,hM⟩ := physical_zerilli_frobenius_identification lam ((N:ℂ)/2) hlam2 hs hlarge
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  refine ⟨min M (Real.log R⁻¹),?_⟩
  intro X hX
  have hx : R*‖-Complex.exp (X:ℂ)‖ < 1 := by
    have he : Real.exp X < R⁻¹ := by
      rw [←Real.exp_log (inv_pos.mpr hR)]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hX (min_le_right _ _))
    simp only [norm_neg,Complex.norm_exp,Complex.ofReal_re]
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left he hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have hr := physical_frobenius_horizon_residue (physicalZerilliCoeff lam) N X
    (physical_zerilli_coeff_zero lam) hN hC hR hb hx
  have hid := hM (lt_of_lt_of_le hX (min_le_left _ _))
  dsimp only at hid
  rw [hid] at hr
  exact hr

end RWZ
