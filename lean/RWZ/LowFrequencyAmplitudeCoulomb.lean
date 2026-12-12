import RWZ.LowFrequencyAmplitudeApproach
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace RWZ
open Set Filter Complex
open scoped Topology

noncomputable def lowFrequencyAmplitudeCoulomb (s : ℂ) : ℂ := Complex.exp (s*Complex.log s)

theorem low_frequency_amplitude_log_norm_bound (s : ℂ) :
    ‖Complex.log s‖ ≤ |Real.log ‖s‖|+Real.pi := by
  calc
    _ ≤ ‖(Real.log ‖s‖:ℂ)‖+‖(Complex.arg s:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖s‖|+|Complex.arg s| := by simp [norm_mul,Real.norm_eq_abs]
    _ ≤ _ := add_le_add_left (Complex.abs_arg_le_pi s) _

/-- Full complex-zero limit, including both sides of the principal cut.
No bank-specific UP error is subtracted in this statement. -/
theorem low_frequency_amplitude_slog_zero :
    Tendsto (fun s : ℂ => s*Complex.log s) (𝓝 0) (𝓝 0) := by
  have hlog : Tendsto (fun s : ℂ => ‖s‖*Real.log ‖s‖) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.comp continuous_norm).tendsto (0:ℂ)
  have hn : Tendsto (fun s : ℂ => ‖s‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:ℂ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun s => norm_nonneg (s*Complex.log s))
    (fun s => show ‖s*Complex.log s‖ ≤ |‖s‖*Real.log ‖s‖|+Real.pi*‖s‖ from by
      rw [norm_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
      nlinarith [mul_le_mul_of_nonneg_left (low_frequency_amplitude_log_norm_bound s) (norm_nonneg s)])
  simpa using hlog.abs.add (hn.const_mul Real.pi)

theorem low_frequency_amplitude_coulomb_zero :
    Tendsto lowFrequencyAmplitudeCoulomb (𝓝 (0:ℂ)) (𝓝 1) := by
  simpa [lowFrequencyAmplitudeCoulomb] using
    (Complex.continuous_exp.tendsto (0:ℂ)).comp low_frequency_amplitude_slog_zero

theorem low_frequency_amplitude_coulomb_ne_zero (s : ℂ) : lowFrequencyAmplitudeCoulomb s ≠ 0 :=
  Complex.exp_ne_zero _

/-- ACTUAL Coulomb-normalized scaled UP, both rows. Only its leading
limit is concluded; common analytic first jet/branch remainder is OPEN. -/
theorem low_frequency_amplitude_actual_coulomb_normalized_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
      (lowFrequencyAmplitudeCoulomb a.val)⁻¹ • (a.val^ell • ContinuedUP.state p ell σ a.val X))
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  have ht : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell)) (𝓝 0) :=
    (continuous_subtype_val.tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left nhdsWithin_le_nhds
  have hc := (low_frequency_amplitude_coulomb_zero.comp ht).inv₀ (by norm_num : (1:ℂ)≠0)
  simpa only [inv_one,one_smul] using hc.smul
    (low_frequency_amplitude_actual_state_limit p ell hell hσ X)

end RWZ
