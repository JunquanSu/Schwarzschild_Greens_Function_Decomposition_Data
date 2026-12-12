import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace RWZ.SpectralContourPole
open Set Filter Metric Complex FormalMultilinearSeries
open scoped Topology

/-- Higher-order local Cauchy formula from uniqueness of the actual
analytic power series. The numerator need not be entire. -/
theorem local_high_cauchy {g : ℂ→ℂ} {a : ℂ} {r : ℝ}
    (hr : 0<r) (hg : AnalyticOnNhd ℂ g (closedBall a r)) (n : ℕ) :
    (∮ z in C(a,r),g z/(z-a)^(n+1))=
      (2*Real.pi*I)*(iteratedDeriv n g a/(n.factorial:ℂ)) := by
  let R : NNReal := ⟨r,hr.le⟩
  have hd : DifferentiableOn ℂ g (closedBall a R) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hR : 0<R := hr
  have hp := (hd.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have ha : AnalyticAt ℂ g a := hg a (mem_closedBall_self hr.le)
  have he := hp.eq_formalMultilinearSeries ha.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) he
  dsimp only at hc
  rw [cauchyPowerSeries_apply] at hc
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,one_smul,
    FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,one_mul] at hc
  have hi : (∮ z in C(a,r),(1/(z-a))^n*((z-a)⁻¹*g z))=
      (∮ z in C(a,r),g z/(z-a)^(n+1)) := by
    congr 1
    funext z
    simp only [one_div,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring
  change (2*Real.pi*I:ℂ)⁻¹*
    (∮ z in C(a,r),(1/(z-a))^n*((z-a)⁻¹*g z))=
      iteratedDeriv n g a/(n.factorial:ℂ) at hc
  rw [hi] at hc
  have hpi : (2*Real.pi*I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  calc
    _=(2*Real.pi*I)*((2*Real.pi*I:ℂ)⁻¹*
        (∮ z in C(a,r),g z/(z-a)^(n+1))) := by rw [←mul_assoc,mul_inv_cancel₀ hpi,one_mul]
    _=_ := by rw [hc]

end RWZ.SpectralContourPole
