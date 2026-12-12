import RWZ.LowFrequencyAmplitudeBankZeroResponseOrdered
import Mathlib.MeasureTheory.Integral.Prod

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Genuine weighted Fubini for two ordered columns on a logarithmic
source. Separate actual column continuity suffices by Caratheodory; no
double-integrability or interchange is assumed by the actual consumer. -/
theorem low_frequency_amplitude_zero_response_weighted_fubini {w v g : ℝ → ℂ}
    (K : LowFrequencyAmplitudeOrderedKernel w) (L : LowFrequencyAmplitudeOrderedKernel v)
    (hw : Integrable w)
    (hv : Integrable (fun u => ‖v u‖*lowFrequencyAmplitudeResolventLogWeight u))
    (hg : Continuous g) {D : ℝ} (_hD : 0≤D)
    (hb : ∀ u, ‖g u‖≤D*lowFrequencyAmplitudeResolventLogWeight u) (X : ℝ) :
    Integrable (Function.uncurry (fun u z : ℝ => K.kernel X u*L.kernel u z*g z)) (volume.prod volume) ∧
      (∫ u, K.kernel X u*(∫ z,L.kernel u z*g z))=
        ∫ z,(∫ u,K.kernel X u*L.kernel u z)*g z := by
  have hm : StronglyMeasurable (Function.uncurry (fun u z : ℝ => K.kernel X u*L.kernel u z*g z)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun z => (((K.row X).mul (L.column z)).mul continuous_const))
      (fun u => ((continuous_const.mul (L.row u)).mul hg).stronglyMeasurable)
  have hmajor : Integrable (fun p : ℝ × ℝ => ‖w p.1‖*(D*(‖v p.2‖*lowFrequencyAmplitudeResolventLogWeight p.2)))
      (volume.prod volume) := hw.norm.mul_prod (hv.const_mul D)
  have hd : Integrable (Function.uncurry (fun u z : ℝ => K.kernel X u*L.kernel u z*g z)) (volume.prod volume) := by
    apply hmajor.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      change ‖K.kernel X p.1*L.kernel p.1 p.2*g p.2‖≤_
      simp only [norm_mul]
      exact (mul_le_mul (mul_le_mul (K.bound X p.1) (L.bound p.1 p.2) (norm_nonneg _) (norm_nonneg _))
        (hb p.2) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
  refine ⟨hd,?_⟩
  calc
    _ = ∫ u,∫ z,K.kernel X u*L.kernel u z*g z := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by
        dsimp only
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun z => by ring))
    _ = ∫ z,∫ u,K.kernel X u*L.kernel u z*g z := integral_integral_swap hd
    _ = _ := by simp_rw [integral_mul_const]

end RWZ
