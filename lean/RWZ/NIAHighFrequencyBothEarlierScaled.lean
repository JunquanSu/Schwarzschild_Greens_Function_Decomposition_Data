import RWZ.NIAHighFrequencyBothRate
import RWZ.NIAHighFrequencyEarlier

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem actual_earlier_scaled_error (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y d : ℝ} (hX : X≠0) (hY : Y≠0) (hd : 0<d) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ N : ℕ, ν0≤(N:ℝ) → ∀ x : ℝ, x∈Icc (0:ℝ) 1 →
      ‖earlierScale d N*actualTimeDensity p ell hell ((N:ℝ)+x) X Y (spatialBudget X Y-d)-
        ((Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x):ℝ):ℂ)‖≤
      C*Real.exp d/Real.sqrt (N:ℝ)+Real.exp d/(Real.pi*(N:ℝ)) := by
  obtain ⟨νr,C,hνr,hC,hr⟩ := actual_density_rate p ell hell hX hY
  refine ⟨max νr 1,C,hνr.trans_le (le_max_left _ _),hC,?_⟩
  intro N hN x hx
  have hN1 : 1≤(N:ℝ) := (le_max_right _ _).trans hN
  have hNp : 0<(N:ℝ) := zero_lt_one.trans_le hN1
  have hνr' : νr≤(N:ℝ)+x := ((le_max_left _ _).trans hN).trans (by linarith only [hx.1])
  have he := hr ((N:ℝ)+x) hνr' (spatialBudget X Y-d)
  rw [show -((N:ℝ)+x)*(spatialBudget X Y-d-spatialBudget X Y)=d*((N:ℝ)+x) by ring] at he
  have hsmall := earlier_scaled_remainder hNp hd hC.le hx he
  change ‖earlierScale d N*(actualTimeDensity p ell hell ((N:ℝ)+x) X Y (spatialBudget X Y-d)-
    dominantTimeModel p ((N:ℝ)+x) X Y (spatialBudget X Y-d))‖≤_ at hsmall
  rw [mul_sub] at hsmall
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (earlierScale d N*dominantTimeModel p ((N:ℝ)+x) X Y (spatialBudget X Y-d)) _).trans
    (add_le_add hsmall (earlier_model_scaled_error p N X Y hNp hd hx))

end RWZ.NIAHighFrequency
