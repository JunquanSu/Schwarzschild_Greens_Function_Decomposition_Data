import RWZ.PhysicalFrobeniusHorizon
import RWZ.ComplexHorizonLocal

namespace RWZ
open Complex Filter Set
open scoped Topology
set_option maxHeartbeats 800000

/-- Local identification with the existing constructed boundary-normalized
complex horizon family. Inputs are the potential itself, its Taylor source
identity, and primitive regularity; no physical solution bound is assumed. -/
theorem physical_frobenius_horizon_identification (w : ℕ → ℂ) (V : ℝ → ℝ) (s : ℂ)
    (hs : 0 < s.re) (hV : MeasureTheory.Integrable V) (hVc : Continuous V)
    (hlarge : potentialMass V < ‖s‖) (hw0 : w 0 = 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (M : ℝ) (hdom : ∀ X < M, R*Real.exp X < 1)
    (hsource : ∀ X < M, (∑' j, w j*(-Complex.exp (X:ℂ))^j) = (V X:ℂ)) :
    EqOn (fun X : ℝ => physicalFrobeniusHorizon w s X) (complexHorizonIN V s) (Iio M) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hnon (m : ℕ) (hm : 0 < m) : (m:ℂ)+2*s ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    have hn : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  let f := fun X : ℝ => physicalFrobeniusHorizon w s X
  let J := fun X : ℝ => physicalFrobeniusHorizonState w s X
  have hdx (X : ℝ) (hX : X < M) : R*‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using hdom X hX
  have hf (X : ℝ) (hX : X < M) : HasDerivAt f (J X) X :=
    (physical_frobenius_horizon_derivative w s X hC hR hw (hdx X hX)).comp_ofReal
  have hJ (X : ℝ) (hX : X < M) : HasDerivAt J ((s^2+(V X:ℂ))*f X) X := by
    have h := (physical_frobenius_horizon_state_derivative w s X hw0 hnon hC hR hw (hdx X hX)).comp_ofReal
    rwa [hsource X hX] at h
  apply complex_horizon_in_ode_unique_left hs hV hlarge hVc M
  · intro X hX
    exact (hf X hX).differentiableAt.hasDerivAt
  · intro X hX
    apply (hJ X hX).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact (hf Y hY).deriv
  · exact physical_frobenius_horizon_unit w s hC hR hw
  · have hu := physical_frobenius_horizon_state_unit w s hs0 hC hR hw
    apply hu.congr'
    filter_upwards [eventually_lt_atBot M] with X hX
    rw [(hf X hX).deriv]

/-- Actual axial physical potential, with no Taylor-source hypothesis left
to the caller. The half-line endpoint is constructed from the convergence
radius and the actual exterior source identity. -/
theorem physical_rw_frobenius_identification (L : ℝ) (s : ℂ)
    (hL : 6 ≤ L) (hs : 0 < s.re) (hlarge : potentialMass (physicalRW L) < ‖s‖) :
    ∃ M : ℝ, EqOn (fun X : ℝ => physicalFrobeniusHorizon (physicalRWCoeff L) s X)
      (complexHorizonIN (physicalRW L) s) (Iio M) := by
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexRW L)
    (physical_complex_rw_analytic L 0 (by simp))
  let M := min 0 (Real.log R⁻¹)
  have hdom (X : ℝ) (hX : X < M) : R*Real.exp X < 1 := by
    have he : Real.exp X < R⁻¹ := by
      rw [←Real.exp_log (inv_pos.mpr hR)]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hX (min_le_right _ _))
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left he hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  refine ⟨M,physical_frobenius_horizon_identification _ _ s hs
    (physical_rw_integrable hL) (physical_rw_continuous L) hlarge
    (physical_rw_coeff_zero L) hC hR hb M hdom ?_⟩
  intro X hX
  have hx0 : X < 0 := lt_of_lt_of_le hX (min_le_left _ _)
  convert (physical_rw_source_taylor L X hx0).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

theorem physical_zerilli_frobenius_identification (lam : ℝ) (s : ℂ)
    (hlam2 : 2 ≤ lam) (hs : 0 < s.re) (hlarge : potentialMass (physicalZerilli lam) < ‖s‖) :
    ∃ M : ℝ, EqOn (fun X : ℝ => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
      (complexHorizonIN (physicalZerilli lam) s) (Iio M) := by
  have hlam : 0 < lam := by linarith
  obtain ⟨C,R,hC,hR,hb⟩ := physical_taylor_exponential_bound (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic hlam 0 (by simp))
  let M := min 0 (Real.log R⁻¹)
  have hdom (X : ℝ) (hX : X < M) : R*Real.exp X < 1 := by
    have he : Real.exp X < R⁻¹ := by
      rw [←Real.exp_log (inv_pos.mpr hR)]
      exact Real.exp_lt_exp.mpr (lt_of_lt_of_le hX (min_le_right _ _))
    calc
      _ < R*R⁻¹ := mul_lt_mul_of_pos_left he hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  refine ⟨M,physical_frobenius_horizon_identification _ _ s hs
    (physical_zerilli_integrable hlam2) (physical_zerilli_continuous hlam2) hlarge
    (physical_zerilli_coeff_zero lam) hC hR hb M hdom ?_⟩
  intro X hX
  have hx0 : X < 0 := lt_of_lt_of_le hX (min_le_left _ _)
  convert (physical_zerilli_source_taylor hlam X hx0).tsum_eq using 1
  apply tsum_congr
  intro j
  unfold physicalSourceCoeff
  rw [Complex.ofReal_exp,show -Complex.exp (X:ℂ) = (-1)*Complex.exp (X:ℂ) by ring,mul_pow]
  ring

end RWZ
