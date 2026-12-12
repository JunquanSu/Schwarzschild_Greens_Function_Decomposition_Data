import RWZ.LowFrequencyAmplitudeOrigin
import RWZ.FrequencyContourMeromorphicHorizon
import Mathlib.Topology.Piecewise

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_origin_integral_UP_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ ν : ℝ} (hσ : σ=1 ∨ σ= -1) (hν : 0 < ν) (X : ℝ) :
    ContinuousAt (fun μ : ℝ => ContinuedUP.state p ell σ (-(μ:ℂ)) X) ν := by
  have ht : ContinuousAt (fun μ : ℝ => -(μ:ℂ)) ν := by fun_prop
  have h : ContinuousAt (fun μ : ℝ => bankDerivativeUPState p ell σ (-(μ:ℂ)) X) ν :=
    (FrequencyContourMeromorphic.actual_UP_germ_analytic p ell hell hσ hν X).continuousAt.comp
      (f:=fun μ : ℝ => -(μ:ℂ)) ht
  have he (μ : ℝ) (hμ : 0 < μ) : bankDerivativeUPState p ell σ (-(μ:ℂ)) X=
      ContinuedUP.state p ell σ (-(μ:ℂ)) X :=
    bank_derivative_UP_overlap p ell hell hσ (FrequencyContourMeromorphic.nia_tilt_domain hμ σ)
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hμ.ne'))
      (by simp [damping,speed,Complex.mul_re]) X
  change Tendsto (fun μ : ℝ => ContinuedUP.state p ell σ (-(μ:ℂ)) X) (𝓝 ν)
    (𝓝 (ContinuedUP.state p ell σ (-(ν:ℂ)) X))
  rw [←he ν hν]
  apply h.congr'
  filter_upwards [eventually_gt_nhds hν] with μ hμ
  exact he μ hμ

theorem low_frequency_amplitude_origin_integral_H_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν : ℝ} (hν : 0 < ν) (hνq : ν < (1/4:ℝ)) (X : ℝ) :
    ContinuousAt (fun μ : ℝ => ((ContinuedUP.incoming p ell hell (-(μ:ℂ))).value X,
      deriv (ContinuedUP.incoming p ell hell (-(μ:ℂ))).value X)) ν := by
  have hn : ‖-(ν:ℂ)‖ < (1/4:ℝ) := by simpa [Real.norm_eq_abs,abs_of_pos hν] using hνq
  have hh := low_frequency_actual_horizon_rows_analytic (staticInfinityExpansion p ell hell) X (-(ν:ℂ)) hn
  change AnalyticAt ℂ (fun s => (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) ∧
    AnalyticAt ℂ (fun s => deriv (ContinuedUP.incoming p ell hell s).value X) (-(ν:ℂ)) at hh
  have ht : ContinuousAt (fun μ : ℝ => -(μ:ℂ)) ν := by fun_prop
  exact (hh.1.continuousAt.prodMk hh.2.continuousAt).comp (f:=fun μ : ℝ => -(μ:ℂ)) ht

theorem low_frequency_amplitude_origin_integral_W_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ ν : ℝ} (hσ : σ=1 ∨ σ= -1) (hν : 0 < ν) (hνq : ν < (1/4:ℝ)) :
    ContinuousAt (fun μ : ℝ => ContinuedUP.fullW p ell hell σ (-(μ:ℂ))) ν := by
  have hh := low_frequency_amplitude_origin_integral_H_continuousAt p ell hell hν hνq 1
  have hu := low_frequency_amplitude_origin_integral_UP_continuousAt p ell hell hσ hν 1
  have he : (fun μ : ℝ => ContinuedUP.fullW p ell hell σ (-(μ:ℂ)))=
      fun μ : ℝ => (ContinuedUP.incoming p ell hell (-(μ:ℂ))).value 1*
        (ContinuedUP.state p ell σ (-(μ:ℂ)) 1).2-
      (ContinuedUP.state p ell σ (-(μ:ℂ)) 1).1*deriv (ContinuedUP.incoming p ell hell (-(μ:ℂ))).value 1 := by
    funext μ
    rw [ContinuedUP.fullW_at p ell hell σ (-(μ:ℂ)) 1]
    rfl
  rw [he]
  exact (hh.fst.mul hu.snd).sub (hu.fst.mul hh.snd)

/-- Actual bank continuity at each sufficiently small nonzero NIA
frequency. The later physical consumer discharges the nonzero W premise
from the actual v5 origin theorem, rather than assuming continuity/L1. -/
theorem low_frequency_amplitude_origin_integral_green_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ ν : ℝ} (hσ : σ=1 ∨ σ= -1) (hν : 0 < ν) (hνq : ν < (1/4:ℝ))
    (hW : ContinuedUP.fullW p ell hell σ (-(ν:ℂ)) ≠ 0) (X Y : ℝ) :
    ContinuousAt (fun μ : ℝ => ContinuedUP.green p ell hell σ (-(μ:ℂ)) X Y) ν := by
  have hh := (low_frequency_amplitude_origin_integral_H_continuousAt p ell hell hν hνq (min X Y)).fst
  have hu := (low_frequency_amplitude_origin_integral_UP_continuousAt p ell hell hσ hν (max X Y)).fst
  have hw := low_frequency_amplitude_origin_integral_W_continuousAt p ell hell hσ hν hνq
  exact (hh.mul hu).div hw hW

end RWZ
