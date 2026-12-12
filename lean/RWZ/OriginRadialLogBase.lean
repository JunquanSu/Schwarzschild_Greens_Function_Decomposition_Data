import RWZ.OriginFrobeniusState
import RWZ.SpecialFrequencyMiracleTaylor
import Mathlib.Analysis.Analytic.Uniqueness

namespace RWZ.OriginRadialLog
open Set Filter Complex FormalMultilinearSeries
open scoped Topology

noncomputable def denominator (L : ℝ) (ν r : ℂ) : ℂ :=
  (r-1)*(originRegularSum L ν r)^2

/-- The actual analytic factor of the reduction-of-order integrand;
the full integrand is rho^-5 times this factor. -/
noncomputable def regularizer (L : ℝ) (ν r : ℂ) : ℂ := (denominator L ν r)⁻¹

theorem regular_hasFPower (L : ℝ) (ν : ℂ) :
    HasFPowerSeriesAt (originRegularSum L ν)
      (FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)
  have hK : 0<originCoefficientScale L ν := by linarith [origin_coefficient_scale_ge_one L ν]
  have hr : 0<(originConvergenceRadius L ν:ℝ) := inv_pos.mpr hK
  have hp : 0<p.radius := lt_of_lt_of_le (by exact_mod_cast hr) (origin_regular_series_radius L ν)
  have h := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  change HasFPowerSeriesAt (FormalMultilinearSeries.ofScalarsSum (originRegularCoeff L ν))
    (FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)) 0 at h
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum,smul_eq_mul,originRegularSum] using h

theorem actual_regular_jets (L : ℝ) (ν : ℂ) (n : ℕ) :
    miracleJet (originRegularSum L ν) n=originRegularCoeff L ν n := by
  have he := (regular_hasFPower L ν).eq_formalMultilinearSeries
    (miracle_has_taylor (origin_regular_sum_analytic L ν 0 (by simp)))
  have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ=>p.coeff n) he
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h.symm

theorem denominator_zero (L : ℝ) (ν : ℂ) : denominator L ν 0= -1 := by
  simp [denominator,origin_regular_sum_zero]

theorem denominator_analytic (L : ℝ) (ν : ℂ) : AnalyticAt ℂ (denominator L ν) 0 :=
  (analyticAt_id.sub analyticAt_const).mul ((origin_regular_sum_analytic L ν 0 (by simp)).pow 2)

theorem regularizer_analytic (L : ℝ) (ν : ℂ) : AnalyticAt ℂ (regularizer L ν) 0 :=
  (denominator_analytic L ν).inv (by rw [denominator_zero];norm_num)

theorem regularizer_zero (L : ℝ) (ν : ℂ) : regularizer L ν 0= -1 := by
  rw [regularizer,denominator_zero]
  norm_num

private theorem constant_iterated (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun _ : ℂ=>c)=fun _=>if n=0 then c else 0 := by
  induction n generalizing c with
  | zero => simp only [iteratedDeriv_zero,ite_true]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    rw [show (deriv (fun _ : ℂ=>c))=(fun _ : ℂ=>0) by ext x;simp]
    rw [ih]
    simp

theorem constant_jet (c : ℂ) (n : ℕ) :
    miracleJet (fun _ : ℂ=>c) n=if n=0 then c else 0 := by
  unfold miracleJet
  rw [constant_iterated]
  by_cases hn : n=0
  · simp [hn]
  · simp [hn]

theorem actual_inverse_jet_relation (L : ℝ) (ν : ℂ) (n : ℕ) :
    (∑j∈Finset.range (n+1),miracleJet (denominator L ν) j*miracleJet (regularizer L ν) (n-j))=
      if n=0 then 1 else 0 := by
  have ha := denominator_analytic L ν
  have hn : denominator L ν 0≠0 := by rw [denominator_zero];norm_num
  have he : (fun z=>denominator L ν z*regularizer L ν z) =ᶠ[𝓝 (0:ℂ)] (fun _=>1) := by
    filter_upwards [ha.continuousAt.eventually (eventually_ne_nhds hn)] with z hz
    exact mul_inv_cancel₀ hz
  have hj : miracleJet (fun z=>denominator L ν z*regularizer L ν z) n=(if n=0 then 1 else 0) := by
    unfold miracleJet
    rw [he.iteratedDeriv_eq n,constant_iterated]
    by_cases hn : n=0
    · simp [hn]
    · simp [hn]
  rw [miracle_jet_mul ha (regularizer_analytic L ν) n] at hj
  exact hj

end RWZ.OriginRadialLog
