import RWZ.RetardedInverseWeakTestFourier
import RWZ.RetardedInverseWeakUniform

/-! Absolute xi-times-X pairings for actual bounded line kernels and
transformed compact smooth tests. Generic scalar multipliers will include Q. -/
namespace RWZ.RetardedInverseWeak
open Set Filter MeasureTheory RetardedInverse
open scoped Topology ContDiff

/-- A bounded measurable line kernel times a transformed compact test is L1,
including any continuous spatial multiplier on that test's compact support. -/
theorem bounded_test_spectral_integrable (R : ℝ → ℝ → ℂ)
    (hR : Measurable (Function.uncurry R)) (D : ℝ) (hD : 0≤D)
    (hb : ∀ ξ X : ℝ, ‖R ξ X‖≤D) (q : ℝ → ℂ) (hq : Continuous q)
    {F : ℝ×ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    Integrable (fun P : ℝ×ℝ => R P.1 P.2*q P.2*temporalAngular F P.1 P.2)
      (volume.prod volume) := by
  obtain ⟨C,hC,K,hK,ht⟩ := temporalAngular_uniform hF hFc
  obtain ⟨M,hM⟩ := hK.bddAbove_image hq.norm.continuousOn
  let N := max M 0
  have hN : 0≤N := le_max_right _ _
  have hqN (X : ℝ) (hX : X∈K) : ‖q X‖≤N :=
    (hM ⟨X,hX,rfl⟩).trans (le_max_left _ _)
  have hf : Integrable (fun ξ : ℝ => (D*N*C)/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (D*N*C)
  have hiK : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const.mpr (Or.inr hK.measure_lt_top))
  have hmajor : Integrable (fun P : ℝ×ℝ => ((D*N*C)/(1+P.1^2))*(K.indicator (fun _ => (1:ℝ)) P.2))
      (volume.prod volume) := hf.mul_prod hiK
  have hm : Measurable (fun P : ℝ×ℝ => R P.1 P.2*q P.2*temporalAngular F P.1 P.2) :=
    (hR.mul (hq.measurable.comp measurable_snd)).mul (temporalAngular_joint_measurable hF.continuous hFc)
  apply hmajor.mono' hm.aestronglyMeasurable
  filter_upwards [] with P
  by_cases hX : P.2∈K
  · have htP := ht P.1 P.2
    simp only [indicator_of_mem hX,mul_one] at htP ⊢
    simp only [norm_mul]
    calc
      _ ≤ (D*N)*(C/(1+P.1^2)) := mul_le_mul
        (mul_le_mul (hb P.1 P.2) (hqN P.2 hX) (norm_nonneg _) hD) htP
        (norm_nonneg _) (mul_nonneg hD hN)
      _ = _ := by ring
  · have htP : ‖temporalAngular F P.1 P.2‖≤0 := by
      simpa only [indicator_of_not_mem hX,mul_zero] using ht P.1 P.2
    have hz := norm_eq_zero.mp (le_antisymm htP (norm_nonneg _))
    simp only [hz,mul_zero,norm_zero,indicator_of_not_mem hX,le_refl]

/-- Explicit c-weight angular Fourier dictionary for an arbitrary test function. -/
theorem laplaceTest_as_angular (φ : ℝ×ℝ → ℂ) (c ξ X : ℝ) :
    laplaceTest φ (lineS c ξ) X = temporalAngular (laplaceWeighted φ (c:ℂ)) ξ X := by
  unfold temporalAngular
  rw [angularFT_integral]
  unfold laplaceTest laplaceWeighted
  apply integral_congr_ae
  filter_upwards [] with T
  have he : Complex.exp (lineS c ξ*(T:ℂ)) =
      Complex.exp (-Complex.I*(ξ:ℂ)*(T:ℂ))*Complex.exp ((c:ℂ)*(T:ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    unfold lineS
    ring
  rw [he]
  ring

end RWZ.RetardedInverseWeak
#print axioms RWZ.RetardedInverseWeak.bounded_test_spectral_integrable
