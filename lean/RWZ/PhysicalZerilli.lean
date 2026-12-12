import RWZ.PhysicalRW

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

noncomputable def physicalZerilli (lam X : ℝ) : ℝ := zerilliPotential lam (exteriorZ X)
noncomputable def polarMajorant (lam : ℝ) : ℝ := 8*lam^2*(lam+1)+12*lam^2+18*lam+9

theorem zerilli_dominated_by_rw {lam z : ℝ} (hlam : 2 ≤ lam) (hz : z ∈ Ioo 0 1) :
    zerilliPotential lam z ≤ polarMajorant lam * rwPotential 6 z := by
  rcases hz with ⟨hz0,hz1⟩
  have hlam0 : 0 ≤ lam := by linarith
  have hz2 : z^2 ≤ 1 := by nlinarith
  have hz3 : z^3 ≤ 1 := by
    calc
      z^3 = z^2*z := by ring
      _ ≤ 1*1 := mul_le_mul hz2 hz1.le hz0.le zero_le_one
      _ = 1 := by ring
  let N := 8*lam^2*(lam+1)+12*lam^2*z+18*lam*z^2+9*z^3
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNC : N ≤ polarMajorant lam := by
    have h1 := mul_le_mul_of_nonneg_left hz1.le (show 0 ≤ 12*lam^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 18*lam by positivity)
    have h3 := mul_le_mul_of_nonneg_left hz3 (show (0:ℝ) ≤ 9 by norm_num)
    dsimp [N,polarMajorant]
    linarith
  have hden : 1 ≤ (2*lam+3*z)^2 := by nlinarith
  have hratio : N/(2*lam+3*z)^2 ≤ polarMajorant lam :=
    (div_le_self hN hden).trans hNC
  have hE : 0 ≤ (1-z)*z^2 := mul_nonneg (by linarith) (sq_nonneg z)
  have hE' : (1-z)*z^2 ≤ rwPotential 6 z := by
    have hc : (1:ℝ) ≤ 6-3*z := by linarith
    exact (by simpa [rwPotential] using mul_le_mul_of_nonneg_left hc hE)
  have hC : 0 ≤ polarMajorant lam := by dsimp [polarMajorant]; positivity
  calc
    zerilliPotential lam z = ((1-z)*z^2)*(N/(2*lam+3*z)^2) := by dsimp [zerilliPotential,N]; ring
    _ ≤ ((1-z)*z^2)*polarMajorant lam := mul_le_mul_of_nonneg_left hratio hE
    _ ≤ rwPotential 6 z*polarMajorant lam := mul_le_mul_of_nonneg_right hE' hC
    _ = _ := by ring

theorem physical_zerilli_continuous {lam : ℝ} (hlam : 2 ≤ lam) : Continuous (physicalZerilli lam) := by
  have hz : Continuous exteriorZ := continuous_iff_continuousAt.mpr (fun X => (exterior_z_derivative X).continuousAt)
  unfold physicalZerilli zerilliPotential
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro X
    have hx := (exterior_z_mem X).1
    apply pow_ne_zero
    linarith

theorem physical_zerilli_integrable {lam : ℝ} (hlam : 2 ≤ lam) : Integrable (physicalZerilli lam) := by
  apply ((physical_rw_integrable (show (6:ℝ) ≤ 6 by rfl)).const_mul (polarMajorant lam)).mono'
    (physical_zerilli_continuous hlam).aestronglyMeasurable
  apply Eventually.of_forall
  intro X
  change ‖zerilliPotential lam (exteriorZ X)‖ ≤ polarMajorant lam * rwPotential 6 (exteriorZ X)
  rw [Real.norm_of_nonneg (zerilli_positive hlam (exterior_z_mem X).1 (exterior_z_mem X).2).le]
  exact zerilli_dominated_by_rw hlam (exterior_z_mem X)

theorem physical_zerilli_upper_arc {lam : ℝ} (hlam : 2 ≤ lam) (T x y : ℝ) (hT : T < |x-y|) :
    Tendsto (fun R => ∫ θ in (0:ℝ)..π, ‖upperBornDensity (physicalZerilli lam) R T x y θ‖)
      atTop (𝓝 0) :=
  upper_born_absolute_arc_vanishes (physical_zerilli_continuous hlam).measurable
    (physical_zerilli_integrable hlam) T x y hT
end RWZ
