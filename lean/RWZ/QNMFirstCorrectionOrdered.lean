import RWZ.BesselFramePerturbationMass
import RWZ.BesselAffineFramePerturbationFlow

namespace RWZ.QNMFirstCorrection
open Set MeasureTheory Filter intervalIntegral
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The first variation of the EXISTING ordered series, not a new solution. -/
theorem ordered_first_term (A : ℝ → E →L[ℂ] E) (t : ℝ) :
    propagationTerm A 1 t = ∫ u in (0:ℝ)..t,A u := by
  simp [propagationTerm]

variable [CompleteSpace E]

theorem ordered_after_first_split {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) (t : ℝ) :
    propagationSeries A t-ContinuousLinearMap.id ℂ E-propagationTerm A 1 t =
      ∑' n : ℕ,propagationTerm A (n+2) t := by
  have hs : HasSum (fun n : ℕ => propagationTerm A n t) (propagationSeries A t) :=
    (propagation_terms_summable hA t).of_norm.hasSum
  have ht : HasSum (fun n : ℕ => propagationTerm A (n+2) t)
      (propagationSeries A t-(ContinuousLinearMap.id ℂ E+propagationTerm A 1 t)) := by
    convert (hasSum_nat_add_iff' 2).2 hs using 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      show propagationTerm A 0 t=ContinuousLinearMap.id ℂ E from rfl]
  rw [ht.tsum_eq]
  abel

/-- Genuine L1-mass bound on the second-and-higher ordered interactions. -/
theorem ordered_after_first_bound {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) {t : ℝ} (ht : 0≤t) :
    ‖propagationSeries A t-ContinuousLinearMap.id ℂ E-propagationTerm A 1 t‖≤
      Real.exp (besselFramePerturbationMass A t)-1-besselFramePerturbationMass A t := by
  have hs : HasSum (fun n : ℕ => besselFramePerturbationMass A t^n/(n.factorial:ℝ))
      (Real.exp (besselFramePerturbationMass A t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have htail : HasSum (fun n : ℕ => besselFramePerturbationMass A t^(n+2)/((n+2).factorial:ℝ))
      (Real.exp (besselFramePerturbationMass A t)-1-besselFramePerturbationMass A t) := by
    convert (hasSum_nat_add_iff' 2).2 hs using 1
    simp [Finset.sum_range_succ]
    ring
  rw [ordered_after_first_split hA t]
  exact tsum_of_norm_bounded htail (fun n => bessel_frame_perturbation_term_mass_bound hA (n+2) t ht)

theorem ordered_after_first_quadratic {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) {t : ℝ} (ht : 0≤t)
    (hm : besselFramePerturbationMass A t≤1) :
    ‖propagationSeries A t-ContinuousLinearMap.id ℂ E-propagationTerm A 1 t‖≤
      (besselFramePerturbationMass A t)^2 := by
  have hp := bessel_frame_perturbation_mass_nonneg (A:=A) ht
  exact (ordered_after_first_bound hA ht).trans (by
    have hr := Real.abs_exp_sub_one_sub_id_le (show |besselFramePerturbationMass A t|≤1 by
      rwa [abs_of_nonneg hp])
    exact (le_abs_self _).trans hr)

end RWZ.QNMFirstCorrection
