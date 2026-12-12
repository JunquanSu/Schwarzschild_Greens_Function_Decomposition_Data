import RWZ.PhysicalFrobeniusPropagationFlow

/-! Actual cumulative-norm factorial bound for the EXISTING ordered series.
Its consumer below uses the explicitly constructed actual Bessel interaction.
The only premise here is continuity of the generator, not a solution bound. -/
namespace RWZ
open Set MeasureTheory Filter intervalIntegral
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def besselFramePerturbationMass (A : ℝ → E →L[ℂ] E) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ‖A u‖

theorem bessel_frame_perturbation_mass_hasDerivAt {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) (t : ℝ) :
    HasDerivAt (besselFramePerturbationMass A) ‖A t‖ t :=
  (hA.norm.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem bessel_frame_perturbation_mass_continuous {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) : Continuous (besselFramePerturbationMass A) :=
  continuous_iff_continuousAt.mpr (fun t => (bessel_frame_perturbation_mass_hasDerivAt hA t).continuousAt)

theorem bessel_frame_perturbation_mass_nonneg {A : ℝ → E →L[ℂ] E} {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ besselFramePerturbationMass A t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => norm_nonneg _)

theorem bessel_frame_perturbation_mass_moment {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, ‖A u‖ * besselFramePerturbationMass A u ^ n) =
      besselFramePerturbationMass A t ^ (n + 1) / (n + 1 : ℕ) := by
  have hc := bessel_frame_perturbation_mass_continuous hA
  have hd (u : ℝ) (_hu : u ∈ Ioo 0 t) :
      HasDerivAt (fun x => besselFramePerturbationMass A x ^ (n + 1) / (n + 1 : ℕ))
        (‖A u‖ * besselFramePerturbationMass A u ^ n) u := by
    convert ((bessel_frame_perturbation_mass_hasDerivAt hA u).pow (n + 1)).div_const
      ((n + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have hh := integral_eq_sub_of_hasDerivAt_of_le ht
    ((hc.pow (n + 1)).div_const _).continuousOn hd
    ((hA.norm.mul (hc.pow n)).intervalIntegrable 0 t)
  simpa [besselFramePerturbationMass, zero_pow (Nat.succ_ne_zero n)] using hh

variable [CompleteSpace E]

theorem bessel_frame_perturbation_term_mass_bound {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      ‖propagationTerm A n t‖ ≤ besselFramePerturbationMass A t ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t _
    simpa [propagationTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  | succ n ih =>
    intro t ht
    have hi : IntegrableOn (fun u => (A u).comp (propagationTerm A n u)) (Ioc 0 t) :=
      (hA.clm_comp (propagation_term_continuous hA n)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hc := (hA.norm.mul ((bessel_frame_perturbation_mass_continuous hA).pow n)).div_const (n.factorial : ℝ)
    rw [propagationTerm, intervalIntegral.integral_of_le ht]
    calc
      _ ≤ ∫ u : ℝ in Ioc 0 t, ‖(A u).comp (propagationTerm A n u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ in Ioc 0 t, (‖A u‖ * besselFramePerturbationMass A u ^ n) / (n.factorial : ℝ) := by
        apply MeasureTheory.integral_mono_ae hi.norm
          (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hh := (ContinuousLinearMap.opNorm_comp_le (A u) _).trans
          (mul_le_mul_of_nonneg_left (ih u hu.1.le) (norm_nonneg _))
        simpa only [mul_div_assoc] using hh
      _ = besselFramePerturbationMass A t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_div,
          bessel_frame_perturbation_mass_moment hA n ht, Nat.factorial_succ, Nat.cast_mul]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

theorem bessel_frame_perturbation_propagator_error {A : ℝ → E →L[ℂ] E}
    (hA : Continuous A) {t : ℝ} (ht : 0 ≤ t) :
    ‖propagationSeries A t - ContinuousLinearMap.id ℂ E‖ ≤
      Real.exp (besselFramePerturbationMass A t) - 1 := by
  have hsum : HasSum (fun n : ℕ => besselFramePerturbationMass A t ^ n / (n.factorial : ℝ))
      (Real.exp (besselFramePerturbationMass A t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have htail : HasSum (fun n : ℕ => besselFramePerturbationMass A t ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (besselFramePerturbationMass A t) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hsum
  rw [propagation_series_split hA t, add_sub_cancel_left]
  exact tsum_of_norm_bounded htail (fun n => bessel_frame_perturbation_term_mass_bound hA (n + 1) t ht)

end RWZ
