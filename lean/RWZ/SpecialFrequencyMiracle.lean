import RWZ.SpecialFrequencyMiracleTaylor
import RWZ.SpecialFrequencyMiracleRecurrence

namespace RWZ
open Complex Set Filter Finset PowerSeries
open scoped Topology

theorem miracle_seed_taylor_unit {L : ℝ} (hL : 6 ≤ L) :
    physicalTaylorCoeff (miracleSeed L) 0 = 1 := by
  simpa only [physicalTaylorCoeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,
    inv_one,one_mul] using miracle_seed_unit hL

/-- The actual analytic seed supplies every coefficient equation, including
the resonant equation; no recurrence/Taylor input is a caller premise. -/
theorem miracle_seed_recurrence {L : ℝ} (hL : 6 ≤ L) (N : ℕ)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (m : ℕ) (hm : 0 < m) :
    (m:ℂ)*((m:ℂ)-(N:ℂ))*physicalTaylorCoeff (miracleSeed L) m =
      physicalRWCoeff L m+∑ l ∈ Ico 1 m,
        physicalRWCoeff L (m-l)*physicalTaylorCoeff (miracleSeed L) l := by
  have ha : AnalyticAt ℂ (miracleSeed L) 0 := miracle_seed_analytic hL 0 (by simp)
  have ht : AnalyticAt ℂ (miracleTheta (miracleSeed L)) 0 := analyticAt_id.mul ha.deriv
  have htt : AnalyticAt ℂ (miracleTheta (miracleTheta (miracleSeed L))) 0 :=
    analyticAt_id.mul ht.deriv
  have hct : AnalyticAt ℂ (fun z : ℂ =>
      (2*(darbouxGamma L:ℂ))*miracleTheta (miracleSeed L) z) 0 :=
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => 2*(darbouxGamma L:ℂ)) 0).mul ht
  have hw : AnalyticAt ℂ (physicalComplexRW L) 0 := physical_complex_rw_analytic L 0 (by simp)
  have he : (fun z => miracleTheta (miracleTheta (miracleSeed L)) z-
      (2*(darbouxGamma L:ℂ))*miracleTheta (miracleSeed L) z) =ᶠ[𝓝 (0:ℂ)]
      (fun z => physicalComplexRW L z*miracleSeed L z) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with z hz
    exact miracle_seed_euler_equation hL (by simpa using hz)
  have hj : miracleJet (fun z => miracleTheta (miracleTheta (miracleSeed L)) z-
      (2*(darbouxGamma L:ℂ))*miracleTheta (miracleSeed L) z) m =
      miracleJet (fun z => physicalComplexRW L z*miracleSeed L z) m := by
    unfold miracleJet
    rw [he.iteratedDeriv_eq m]
  rw [miracle_jet_sub (f := miracleTheta (miracleTheta (miracleSeed L)))
    (g := fun z : ℂ => (2*(darbouxGamma L:ℂ))*miracleTheta (miracleSeed L) z) htt hct m,
    miracle_jet_const_mul ht (2*(darbouxGamma L:ℂ)) m,
    miracle_jet_euler ht m,miracle_jet_euler ha m,
    miracle_jet_mul (f := physicalComplexRW L) (g := miracleSeed L) hw ha m] at hj
  simp only [miracle_jet_physical] at hj
  change (m:ℂ)*((m:ℂ)*physicalTaylorCoeff (miracleSeed L) m)-
    (2*(darbouxGamma L:ℂ))*((m:ℂ)*physicalTaylorCoeff (miracleSeed L) m) =
      ∑ k ∈ range (m+1), physicalRWCoeff L k*physicalTaylorCoeff (miracleSeed L) (m-k) at hj
  have hunit : coeff ℂ 0 (mk (physicalTaylorCoeff (miracleSeed L))) = 1 := by
    simpa only [coeff_mk] using miracle_seed_taylor_unit hL
  have hc := physical_convolution_coeff (physicalRWCoeff L)
    (mk (physicalTaylorCoeff (miracleSeed L))) (physical_rw_coeff_zero L) hunit hm
  rw [miracle_series_product_coeff] at hc
  simp only [coeff_mk] at hc
  rw [hc] at hj
  have hfreqC : (N:ℂ) = 2*(darbouxGamma L:ℂ) := by exact_mod_cast hfreq
  calc
    _ = (m:ℂ)*((m:ℂ)*physicalTaylorCoeff (miracleSeed L) m)-
      (2*(darbouxGamma L:ℂ))*((m:ℂ)*physicalTaylorCoeff (miracleSeed L) m) := by rw [hfreqC]; ring
    _ = _ := hj

theorem miracle_actual_rw_prefix {L : ℝ} (hL : 6 ≤ L) (N : ℕ)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (m : ℕ) (hm : m < N) :
    physicalTaylorCoeff (miracleSeed L) m =
      physicalFrobeniusCoeff (physicalRWCoeff L) (-(N:ℂ)/2) m :=
  miracle_prefix_unique (physicalRWCoeff L) (physicalTaylorCoeff (miracleSeed L)) N
    (miracle_seed_taylor_unit hL) (miracle_seed_recurrence hL N hfreq) m hm

/-- Actual RW miracle: both the z and q signed obstruction vanish. There is
no assumption about a finite continued IN value, meromorphy or CH selection. -/
theorem miracle_actual_rw_obstruction_zero {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) :
    physicalFrobeniusResidue (physicalRWCoeff L) N = 0 ∧
      physicalSourceResidue (physicalRWCoeff L) N = 0 :=
  miracle_residue_of_seed_recurrence (physicalRWCoeff L)
    (physicalTaylorCoeff (miracleSeed L)) N hN (miracle_seed_taylor_unit hL)
    (miracle_seed_recurrence hL N hfreq)

theorem miracle_ell_two_N8 : physicalFrobeniusResidue (physicalRWCoeff 6) 8 = 0 ∧
    physicalSourceResidue (physicalRWCoeff 6) 8 = 0 :=
  miracle_actual_rw_obstruction_zero (by norm_num) 8 (by norm_num)
    (by norm_num [darbouxGamma])

end RWZ
