import RWZ.NIAHighFrequencyEarlierProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def earlierScale (d : ℝ) (N : ℕ) : ℂ :=
  (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)
noncomputable def earlierWindow (f : ℝ → ℂ) (d : ℝ) (N : ℕ) : ℂ :=
  earlierScale d N*∫ ν in ((N:ℝ)+earlierLeft)..((N:ℝ)+earlierRight),f ν

theorem earlier_scale_zero {d : ℝ} (hd : 0<d) : Tendsto (earlierScale d) atTop (𝓝 0) := by
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) d hd).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)
  have he := (Complex.continuous_ofReal.tendsto 0).comp hr
  simpa only [earlierScale,Function.comp_def,Real.rpow_one,Complex.ofReal_zero] using he

/-- Ordinary convergence forces these ACTUAL integral subwindows to zero.
The existing PIA unit-window consumer has a different interval/domain;
this version uses the fixed one-sign NIA subwindow and only high continuity. -/
theorem earlier_windows_zero_of_improper {f : ℝ → ℂ} {a b d : ℝ} {l : ℂ}
    (hab : b<a) (hd : 0<d) (hc : ContinuousOn f (Ioi b))
    (hl : Tendsto (fun B : ℝ => ∫ ν in a..B,f ν) atTop (𝓝 l)) :
    Tendsto (earlierWindow f d) atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hleft := tendsto_atTop_add_const_right atTop earlierLeft hn
  have hright := tendsto_atTop_add_const_right atTop earlierRight hn
  have hdiff := (hl.comp hright).sub (hl.comp hleft)
  have hw : Tendsto (fun N : ℕ => ∫ ν in ((N:ℝ)+earlierLeft)..((N:ℝ)+earlierRight),f ν)
      atTop (𝓝 0) := by
    simp only [sub_self] at hdiff
    apply hdiff.congr'
    filter_upwards [hleft.eventually_ge_atTop a] with N hNa
    have hLR : (N:ℝ)+earlierLeft≤(N:ℝ)+earlierRight := by
      dsimp [earlierLeft,earlierRight]
      linarith
    have hiA : IntervalIntegrable f volume a ((N:ℝ)+earlierLeft) := by
      apply (hc.mono ?_).intervalIntegrable
      rw [uIcc_of_le hNa]
      exact fun _ hν => hab.trans_le hν.1
    have hiN : IntervalIntegrable f volume ((N:ℝ)+earlierLeft) ((N:ℝ)+earlierRight) := by
      apply (hc.mono ?_).intervalIntegrable
      rw [uIcc_of_le hLR]
      exact fun _ hν => hab.trans_le (hNa.trans hν.1)
    have he := intervalIntegral.integral_add_adjacent_intervals hiA hiN
    change (∫ ν in a..((N:ℝ)+earlierRight),f ν)-(∫ ν in a..((N:ℝ)+earlierLeft),f ν)=_
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using he.symm)
  simpa only [earlierWindow,mul_zero] using (earlier_scale_zero hd).mul hw

end RWZ.NIAHighFrequency
