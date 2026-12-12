import RWZ.SpecialFrequencyCHCoefficients
import RWZ.SpecialFrequencyCHBasis

namespace RWZ
open Complex Finset Filter Set PowerSeries
open scoped Topology
set_option maxHeartbeats 1400000

theorem ch_unit_disk_taylor (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m => physicalTaylorCoeff f m*z^m) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (show DifferentiableOn ℂ f (Metric.ball 0 1) from
      fun z hz => (hf z (by simpa using hz)).differentiableAt.differentiableWithinAt)
    (show z ∈ Metric.ball (0:ℂ) 1 by simpa using hz)
  convert h using 1
  funext m
  simp [physicalTaylorCoeff, smul_eq_mul, mul_comm, mul_left_comm]

theorem ch_seed_euler_taylor {L : ℝ} (hL : 6 ≤ L) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (m:ℂ)*physicalTaylorCoeff (miracleSeed L) m*z^m)
      (miracleTheta (miracleSeed L) z) := by
  have ht := ch_unit_disk_taylor (miracleTheta (miracleSeed L))
    (fun z hz => analyticAt_id.mul (miracle_seed_analytic hL z (by simpa using hz)).deriv) hz
  have hc (m : ℕ) : physicalTaylorCoeff (miracleTheta (miracleSeed L)) m =
      (m:ℂ)*physicalTaylorCoeff (miracleSeed L) m := by
    simpa only [miracle_jet_physical] using
      miracle_jet_euler (miracle_seed_analytic hL 0 (by simp)) m
  simpa only [hc] using ht

theorem ch_shift_hasSum (w : ℕ → ℂ) (N : ℕ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    HasSum (fun m => chShiftCoeff w N m*z^m)
      (z^N*physicalFrobeniusSum w ((N:ℂ)/2) z) := by
  let f := fun m => chShiftCoeff w N m*z^m
  have hp := (physical_frobenius_local_summable w ((N:ℂ)/2) hC hR hw hz).of_norm.hasSum
  have hs : HasSum (fun n => f (n+N)) (z^N*physicalFrobeniusSum w ((N:ℂ)/2) z) := by
    convert hp.mul_left (z^N) using 1
    funext n
    simp only [f,ch_shift_coeff,show N ≤ n+N by omega,ite_true,Nat.add_sub_cancel,pow_add]
    ring
  have hz0 : ∑ m ∈ range N, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    simp [f,ch_shift_coeff,not_le.mpr (mem_range.mp hm)]
  simpa only [hz0,add_zero] using (hasSum_nat_add_iff N).mp hs

theorem ch_shift_euler_hasSum (w : ℕ → ℂ) (N : ℕ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) :
    HasSum (fun m : ℕ => (m:ℂ)*chShiftCoeff w N m*z^m)
      (z^N*((N:ℂ)*physicalFrobeniusSum w ((N:ℂ)/2) z+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 z)) := by
  let f := fun m : ℕ => (m:ℂ)*chShiftCoeff w N m*z^m
  have h0 := (physical_frobenius_local_summable w ((N:ℂ)/2) hC hR hw hz).of_norm.hasSum
  have h1 := (frobenius_euler_weight_summable w ((N:ℂ)/2) hC hR hw 1 hz).of_norm.hasSum
  have hs : HasSum (fun n => f (n+N))
      (z^N*((N:ℂ)*physicalFrobeniusSum w ((N:ℂ)/2) z+
        physicalFrobeniusEulerSum w ((N:ℂ)/2) 1 z)) := by
    convert ((h0.mul_left (N:ℂ)).add h1).mul_left (z^N) using 1
    funext n
    simp only [f,ch_shift_coeff,show N ≤ n+N by omega,ite_true,Nat.add_sub_cancel,pow_add,Nat.cast_add,pow_one]
    ring
  have hz0 : ∑ m ∈ range N, f m = 0 := by
    apply sum_eq_zero
    intro m hm
    simp [f,ch_shift_coeff,not_le.mpr (mem_range.mp hm)]
  simpa only [hz0,add_zero] using (hasSum_nat_add_iff N).mp hs

theorem ch_selected_sum {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖physicalRWCoeff L j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) (hz1 : ‖z‖ < 1) :
    selectionEulerSum (physicalRWCoeff L) N 0 z = miracleSeed L z+
      chDelta L N*z^N*physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) z := by
  have ht := (ch_unit_disk_taylor (miracleSeed L)
    (fun z hz => miracle_seed_analytic hL z (by simpa using hz)) hz1).add
    ((ch_shift_hasSum (physicalRWCoeff L) N hC hR hw hz).mul_left (chDelta L N))
  have he : (fun m => physicalTaylorCoeff (miracleSeed L) m*z^m+
      chDelta L N*(chShiftCoeff (physicalRWCoeff L) N m*z^m)) =
      fun m => selectionCoeff (physicalRWCoeff L) N m*z^m := by
    funext m
    rw [ch_selected_coefficients hL N hN hfreq m]
    ring
  rw [he] at ht
  simpa only [selectionEulerSum,pow_zero,one_mul,mul_assoc] using ht.tsum_eq

theorem ch_selected_euler_sum {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖physicalRWCoeff L j‖ ≤ C*R^j)
    {z : ℂ} (hz : R*‖z‖ < 1) (hz1 : ‖z‖ < 1) :
    selectionEulerSum (physicalRWCoeff L) N 1 z = miracleTheta (miracleSeed L) z+
      chDelta L N*z^N*((N:ℂ)*physicalFrobeniusSum (physicalRWCoeff L) ((N:ℂ)/2) z+
        physicalFrobeniusEulerSum (physicalRWCoeff L) ((N:ℂ)/2) 1 z) := by
  have ht := (ch_seed_euler_taylor hL hz1).add
    ((ch_shift_euler_hasSum (physicalRWCoeff L) N hC hR hw hz).mul_left (chDelta L N))
  have he : (fun m : ℕ => (m:ℂ)*physicalTaylorCoeff (miracleSeed L) m*z^m+
      chDelta L N*((m:ℂ)*chShiftCoeff (physicalRWCoeff L) N m*z^m)) =
      fun m : ℕ => (m:ℂ)*selectionCoeff (physicalRWCoeff L) N m*z^m := by
    funext m
    rw [ch_selected_coefficients hL N hN hfreq m]
    ring
  rw [he] at ht
  simpa only [selectionEulerSum,pow_one,mul_assoc] using ht.tsum_eq

theorem ch_phi_seed {L : ℝ} (hL : 6 ≤ L) (X : ℝ) (hX : X < 0) :
    chPhi L X = Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))*
      miracleSeed L (-Complex.exp (X:ℂ)) := by
  rw [miracleSeed, show -Complex.exp (X:ℂ) = -(Real.exp X:ℂ) by rw [Complex.ofReal_exp],
    physical_complex_rho_exterior X hX]
  unfold chPhi specialXi exteriorZ
  push_cast
  ring

theorem ch_phi_seed_derivative {L : ℝ} (hL : 6 ≤ L) (X : ℝ) (hX : X < 0) :
    deriv (chPhi L) X = Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))*
      (-(darbouxGamma L:ℂ)*miracleSeed L (-Complex.exp (X:ℂ))+
        miracleTheta (miracleSeed L) (-Complex.exp (X:ℂ))) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hX
  have hq := (Complex.hasDerivAt_exp (X:ℂ)).neg
  have ha := (miracle_seed_analytic hL _ (by simpa using hz)).differentiableAt.hasDerivAt.comp (X:ℂ) hq
  have hp := (Complex.hasDerivAt_exp (-(darbouxGamma L:ℂ)*(X:ℂ))).comp (X:ℂ)
    ((hasDerivAt_id (X:ℂ)).const_mul (-(darbouxGamma L:ℂ)))
  have h : HasDerivAt (fun Z : ℂ => Complex.exp (-(darbouxGamma L:ℂ)*Z)*
      miracleSeed L (-Complex.exp Z))
      (Complex.exp (-(darbouxGamma L:ℂ)*(X:ℂ))*
        (-(darbouxGamma L:ℂ)*miracleSeed L (-Complex.exp (X:ℂ))+
          miracleTheta (miracleSeed L) (-Complex.exp (X:ℂ)))) (X:ℂ) := by
    convert hp.mul ha using 1
    dsimp [miracleTheta]
    ring
  have hr := h.comp_ofReal
  have hh : HasDerivAt (chPhi L) _ X := hr.congr_of_eventuallyEq (by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact ch_phi_seed hL Y hY)
  exact hh.deriv

end RWZ
