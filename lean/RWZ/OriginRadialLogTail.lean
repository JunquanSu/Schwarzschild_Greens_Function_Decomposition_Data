import RWZ.OriginRadialLogFrequency

namespace RWZ.OriginRadialLog
open Set Filter Complex FormalMultilinearSeries Finset
open scoped Topology

noncomputable def tail (L : ℝ) (ν : ℂ) (n : ℕ) : ℂ→ℂ :=
  (Function.swap dslope (0:ℂ))^[n] (regularizer L ν)

theorem tail_analytic (L : ℝ) (ν : ℂ) (n : ℕ) : AnalyticAt ℂ (tail L ν n) 0 := by
  have h := (miracle_has_taylor (regularizer_analytic L ν)).has_fpower_series_iterate_dslope_fslope n
  exact h.analyticAt

theorem tail_hasFPower (L : ℝ) (ν : ℂ) (n : ℕ) :
    HasFPowerSeriesAt (tail L ν n)
      (ofScalars ℂ (fun k=>miracleJet (regularizer L ν) (n+k))) 0 := by
  have h := (miracle_has_taylor (regularizer_analytic L ν)).has_fpower_series_iterate_dslope_fslope n
  apply hasFPowerSeriesAt_iff.mpr
  simpa only [coeff_iterate_fslope,coeff_ofScalars,Nat.add_comm] using hasFPowerSeriesAt_iff.mp h

theorem tail_coefficient (L : ℝ) (ν : ℂ) (n : ℕ) : tail L ν n 0=miracleJet (regularizer L ν) n := by
  have h := (tail_hasFPower L ν n).coeff_zero (fun _=>1)
  simpa only [apply_eq_prod_smul_coeff,prod_const,Finset.card_univ,Fintype.card_fin,
    one_pow,one_smul,coeff_ofScalars,Nat.add_zero] using h.symm

theorem actual_finite_division (L : ℝ) (ν : ℂ) (n : ℕ) (r : ℂ) :
    regularizer L ν r=(∑j∈range n,miracleJet (regularizer L ν) j*r^j)+r^n*tail L ν n r := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    have hd : r*tail L ν (n+1) r=tail L ν n r-miracleJet (regularizer L ν) n := by
      have h := sub_smul_dslope (tail L ν n) (0:ℂ) r
      rw [tail_coefficient] at h
      simpa only [tail,Function.iterate_succ_apply',Function.swap,smul_eq_mul,sub_zero] using h
    calc
      _=(∑j∈range n,miracleJet (regularizer L ν) j*r^j)+r^n*tail L ν n r := ih
      _=_ := by
        rw [sum_range_succ,pow_succ]
        linear_combination -r^n*hd

end RWZ.OriginRadialLog
