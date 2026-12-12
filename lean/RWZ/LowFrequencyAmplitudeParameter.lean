import RWZ.LowFrequencyAmplitudeIdentification

namespace RWZ
open Set Filter MeasureTheory intervalIntegral Polynomial
open scoped Topology Interval

abbrev LowFrequencyAmplitudeCone (ell : ℕ) := {s : ℂ // lowFrequencyAmplitudeSector ell s}

def lowFrequencyAmplitudeConeZero (ell : ℕ) : LowFrequencyAmplitudeCone ell :=
  ⟨0,by simpa using low_frequency_amplitude_sector_positive_real ell (le_rfl : (0:ℝ)≤0)⟩

theorem low_frequency_amplitude_envelope_parameter_continuous (ell : ℕ) (r : ℂ) :
    Continuous (fun s => lowFrequencyAmplitudeEnvelope ell s r) := by
  have hP : Continuous (fun z => (lowFrequencyAmplitudeComplexPolynomial ell).eval z) :=
    continuous_iff_continuousAt.mpr (fun z => ((lowFrequencyAmplitudeComplexPolynomial ell).hasDerivAt z).continuousAt)
  exact (hP.comp (continuous_id.mul continuous_const)).div_const (r^ell)

theorem low_frequency_amplitude_reference_parameter_continuous (ell : ℕ) (X : ℝ) :
    Continuous (fun s => lowFrequencyAmplitudeReference ell s X) :=
  (by fun_prop : Continuous (fun s : ℂ => Complex.exp (-s*(X:ℂ)))).mul
    (low_frequency_amplitude_envelope_parameter_continuous ell (exteriorRho X:ℂ))

theorem low_frequency_amplitude_residual_parameter_continuous (ell : ℕ) (r : ℂ) :
    Continuous (fun s => lowFrequencyAmplitudeResidualEnvelope ell s r) := by
  have hP : Continuous (fun z => ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval z) :=
    continuous_iff_continuousAt.mpr (fun z => (((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).hasDerivAt z).continuousAt)
  exact (hP.comp (continuous_id.mul continuous_const)).div_const (r^ell)

theorem low_frequency_amplitude_perturbation_cone_continuous (ell : ℕ) (X : ℝ) :
    Continuous (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudePerturbation ell a.val X) := by
  unfold lowFrequencyAmplitudePerturbation
  apply continuous_const.mul
  apply ((low_frequency_amplitude_residual_parameter_continuous ell (exteriorRho X:ℂ)).comp continuous_subtype_val).div
    ((low_frequency_amplitude_envelope_parameter_continuous ell (exteriorRho X:ℂ)).comp continuous_subtype_val)
  intro a
  exact low_frequency_amplitude_envelope_ne_zero ell a.property
    (lt_trans zero_lt_one (exterior_rho_gt_one X))

theorem low_frequency_amplitude_kernel_cone_continuous (ell : ℕ) (X Y : ℝ) :
    Continuous (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeKernel ell a.val X Y) := by
  by_cases hYX : Y ≤ X
  · simpa only [low_frequency_amplitude_kernel_zero ell _ hYX] using
      (continuous_const : Continuous (fun _ : LowFrequencyAmplitudeCone ell => (0:ℂ)))
  · have hXY : X ≤ Y := (le_of_not_ge hYX)
    simp only [lowFrequencyAmplitudeKernel,max_eq_right hXY]
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _ : ℝ => (4:ℝ))
    · intro a
      exact (low_frequency_amplitude_kernel_integrand_continuous ell a.property Y).aestronglyMeasurable.restrict
    · intro a
      exact Eventually.of_forall (fun Z hZ => by
        rw [uIoc_of_le hXY] at hZ
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) (low_frequency_amplitude_reference_ratio ell a.property hZ.2) 2).trans_eq (by norm_num))
    · exact intervalIntegrable_const
    · exact Eventually.of_forall (fun Z _ => by
        have hY : Continuous (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeReference ell a.val Y) :=
          (low_frequency_amplitude_reference_parameter_continuous ell Y).comp continuous_subtype_val
        have hZ : Continuous (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeReference ell a.val Z) :=
          (low_frequency_amplitude_reference_parameter_continuous ell Z).comp continuous_subtype_val
        exact (hY.div hZ (fun a => low_frequency_amplitude_reference_ne_zero ell a.property Z)).pow 2)

theorem low_frequency_amplitude_comparison_parameter_limit (ell : ℕ) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeComparisonRatio ell a.val a.property X)
      (𝓝 (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyAmplitudeComparisonRatio ell 0 (lowFrequencyAmplitudeConeZero ell).property X)) := by
  let K := fun a : LowFrequencyAmplitudeCone ell => lowFrequencyAmplitudeOrderedPhysical ell a.property
  have hK (t u : ℝ) : Continuous (fun a : LowFrequencyAmplitudeCone ell => (K a).kernel t u) := by
    exact ((low_frequency_amplitude_kernel_cone_continuous ell (max (-t) 0) (-u)).neg).mul
      (low_frequency_amplitude_perturbation_cone_continuous ell (-u))
  exact low_frequency_amplitude_ordered_envelope_tendsto K (K (lowFrequencyAmplitudeConeZero ell))
    (low_frequency_amplitude_weight_integrable ell) (low_frequency_amplitude_weight_continuous ell)
    (fun t u => (hK t u).continuousAt.tendsto) (-X)

end RWZ
