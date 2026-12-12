import RWZ.OriginASResidueHorizonCircle
import RWZ.SpecialFrequencyMiracleTaylor

namespace RWZ
open Real Complex Set Filter Metric Polynomial FormalMultilinearSeries Finset
open scoped Topology

theorem origin_as_residue_exp_jet (v : ℂ) (n : ℕ) :
    miracleJet (fun z : ℂ => Complex.exp (v*z)) n=v^n/(n.factorial:ℂ) := by
  unfold miracleJet
  rw [iteratedDeriv_cexp_const_mul]
  simp only [mul_zero,Complex.exp_zero,mul_one]

theorem origin_as_residue_polynomial_iterated_deriv (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z)=fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    simp only [Function.iterate_succ_apply']
    exact funext (fun z => (Polynomial.hasDerivAt _ z).deriv)

theorem origin_as_residue_polynomial_jet (P : ℂ[X]) (n : ℕ) :
    miracleJet (fun z => P.eval z) n=P.coeff n := by
  unfold miracleJet
  rw [origin_as_residue_polynomial_iterated_deriv]
  change (Polynomial.derivative^[n] P).eval 0/(n.factorial:ℂ)=P.coeff n
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hf]

theorem origin_as_residue_inverse_has_series :
    HasFPowerSeriesAt (fun z : ℂ => (1+z)⁻¹)
      (ofScalars ℂ (fun n => (-1:ℂ)^n)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with z hz
  have hn : ‖-z‖<1 := by simpa only [norm_neg] using mem_ball_zero_iff.mp hz
  have hs := hasSum_geometric_of_norm_lt_one hn
  convert hs using 1
  · ext n
    simp only [coeff_ofScalars,smul_eq_mul,zero_add]
    rw [show (-z)^n=(-1:ℂ)^n*z^n by rw [neg_eq_neg_one_mul z,mul_pow]]
    ring
  · congr 1
    ring

theorem origin_as_residue_inverse_jet (n : ℕ) :
    miracleJet (fun z : ℂ => (1+z)⁻¹) n=(-1:ℂ)^n := by
  have hp := origin_as_residue_inverse_has_series
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  simpa only [coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he

end RWZ
