import RWZ.BesselFramePerturbationInteraction
import RWZ.BesselPerturbation

/-! A proved whole-collar L1 majorant for the actual |z|^-3/2 input.
The harmless point t=0 is excluded only in an a.e. domination proof;
the actual Bessel frame and coefficient are regular there. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselFramePerturbationSymWeight (t : ℝ) : ℝ :=
  besselMatchMajorant t + besselMatchMajorant (-t)

noncomputable def besselFramePerturbationWeightFactor (a : ℝ) : ℝ :=
  max 1 (1 / (a * Real.sqrt a))

theorem bessel_frame_perturbation_majorant_nonneg (t : ℝ) : 0 ≤ besselMatchMajorant t := by
  by_cases ht : 0 < t
  · exact (bessel_match_majorant_pos ht).le
  · rw [bessel_perturbation_majorant_nonpositive (le_of_not_gt ht)]

theorem bessel_frame_perturbation_sym_integrable : Integrable besselFramePerturbationSymWeight :=
  bessel_perturbation_majorant_integrable.add bessel_perturbation_majorant_integrable.comp_neg

theorem bessel_frame_perturbation_sym_nonneg (t : ℝ) : 0 ≤ besselFramePerturbationSymWeight t :=
  add_nonneg (bessel_frame_perturbation_majorant_nonneg t) (bessel_frame_perturbation_majorant_nonneg (-t))

theorem bessel_frame_perturbation_sym_mass : (∫ t : ℝ, besselFramePerturbationSymWeight t) = 8 := by
  have hh : (∫ t : ℝ, besselMatchMajorant t) = 4 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t (ht : t ∉ Ioi (0 : ℝ)) => bessel_perturbation_majorant_nonpositive (le_of_not_gt ht))]
    exact bessel_match_majorant_integral
  simp only [besselFramePerturbationSymWeight]
  rw [integral_add bessel_perturbation_majorant_integrable
    bessel_perturbation_majorant_integrable.comp_neg, integral_neg_eq_self, hh]
  norm_num

theorem bessel_frame_perturbation_sym_abs (t : ℝ) :
    besselFramePerturbationSymWeight t = besselMatchMajorant |t| := by
  rcases le_total 0 t with ht | ht
  · simp [besselFramePerturbationSymWeight, abs_of_nonneg ht,
      bessel_perturbation_majorant_nonpositive (neg_nonpos.mpr ht)]
  · simp [besselFramePerturbationSymWeight, abs_of_nonpos ht,
      bessel_perturbation_majorant_nonpositive ht]

theorem bessel_frame_perturbation_point_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    a ≤ ‖besselFramePerturbationPoint a t‖ ∧ |t| ≤ ‖besselFramePerturbationPoint a t‖ := by
  constructor
  · simpa [besselFramePerturbationPoint, abs_of_pos ha] using
      Complex.abs_re_le_norm (besselFramePerturbationPoint a t)
  · simpa [besselFramePerturbationPoint] using Complex.abs_im_le_norm (besselFramePerturbationPoint a t)

theorem bessel_frame_perturbation_inverse_weight {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    1 / (‖besselFramePerturbationPoint a t‖ * Real.sqrt ‖besselFramePerturbationPoint a t‖) ≤
      besselFramePerturbationWeightFactor a * besselFramePerturbationSymWeight t := by
  have hN := bessel_frame_perturbation_point_norm ha t
  have hr : 0 < |t| := abs_pos.mpr ht
  have hK : 0 ≤ besselFramePerturbationWeightFactor a := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  rw [bessel_frame_perturbation_sym_abs]
  by_cases hr1 : |t| ≤ 1
  · have hbase := one_div_le_one_div_of_le (mul_pos ha (Real.sqrt_pos.2 ha))
      (mul_le_mul hN.1 (Real.sqrt_le_sqrt hN.1) (Real.sqrt_nonneg _) (norm_nonneg _))
    have hfrac : besselFramePerturbationWeightFactor a ≤ besselFramePerturbationWeightFactor a / Real.sqrt |t| := by
      apply (le_div_iff₀ (Real.sqrt_pos.2 hr)).2
      exact mul_le_of_le_one_right hK (Real.sqrt_le_one.mpr hr1)
    simp only [besselMatchMajorant, if_pos hr1]
    have hkbase : 1 / (a * Real.sqrt a) ≤ besselFramePerturbationWeightFactor a := le_max_right 1 _
    exact (hbase.trans hkbase).trans (by simpa only [div_eq_mul_inv, one_mul] using hfrac)
  · have hbase := one_div_le_one_div_of_le (mul_pos hr (Real.sqrt_pos.2 hr))
      (mul_le_mul hN.2 (Real.sqrt_le_sqrt hN.2) (Real.sqrt_nonneg _) (norm_nonneg _))
    simp only [besselMatchMajorant, if_neg hr1]
    exact hbase.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

theorem bessel_frame_perturbation_source_l1 {a b c ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : Continuous q) (hbc : b ≤ c)
    (hqb : ∀ t ∈ Icc b c, ‖q t‖ ≤ ε /
      (‖besselFramePerturbationPoint a t‖ * Real.sqrt ‖besselFramePerturbationPoint a t‖)) :
    (∫ t in b..c, ‖q t‖) ≤ 8 * besselFramePerturbationWeightFactor a * ε := by
  have hK : 0 ≤ ε * besselFramePerturbationWeightFactor a :=
    mul_nonneg hε ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hd : ∀ᵐ t : ℝ ∂volume.restrict (Ioc b c), ‖q t‖ ≤
      (ε * besselFramePerturbationWeightFactor a) * besselFramePerturbationSymWeight t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htn
    have hh : ε / (‖besselFramePerturbationPoint a t‖ * Real.sqrt ‖besselFramePerturbationPoint a t‖) ≤
        (ε * besselFramePerturbationWeightFactor a) * besselFramePerturbationSymWeight t := by
      simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_left (bessel_frame_perturbation_inverse_weight ha htn) hε
    exact (hqb t (Ioc_subset_Icc_self ht)).trans hh
  rw [intervalIntegral.integral_of_le hbc]
  calc
    _ ≤ ∫ t : ℝ in Ioc b c, (ε * besselFramePerturbationWeightFactor a) * besselFramePerturbationSymWeight t :=
      integral_mono_ae (hq.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (bessel_frame_perturbation_sym_integrable.integrableOn.const_mul _) hd
    _ = (ε * besselFramePerturbationWeightFactor a) * ∫ t : ℝ in Ioc b c, besselFramePerturbationSymWeight t :=
      MeasureTheory.integral_const_mul _ _
    _ ≤ (ε * besselFramePerturbationWeightFactor a) * 8 := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← bessel_frame_perturbation_sym_mass]
      exact setIntegral_le_integral bessel_frame_perturbation_sym_integrable
        (Filter.Eventually.of_forall bessel_frame_perturbation_sym_nonneg)
    _ = _ := by ring

end RWZ
