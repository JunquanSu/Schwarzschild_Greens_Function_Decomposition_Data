import RWZ.LowFrequencyAmplitudeTransport
import RWZ.ActualBankDarbouxGreen

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_up_anchor_closed (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.value .polar ell σ s 1 =
      ContinuedUP.first .axial ell σ s 1+
        physicalDarbouxU (multipoleL ell) 1*ContinuedUP.value .axial ell σ s 1 ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*ContinuedUP.first .polar ell σ s 1 =
      (physicalDarbouxU (multipoleL ell) 1^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        ContinuedUP.value .axial ell σ s 1+
        physicalDarbouxU (multipoleL ell) 1*ContinuedUP.first .axial ell σ s 1 := by
  have hr := ContinuedUP.state_eq_spatial .axial ell hell hσ hs hd (by norm_num : (0:ℝ)<1)
  have hz := ContinuedUP.state_eq_spatial .polar ell hell hσ hs hd (by norm_num : (0:ℝ)<1)
  have he := exterior_parity_closed_state ell hell hσ (by norm_num : (0:ℝ)<1) hs hd
  change _ = (_,_) at hr hz
  dsimp only [ContinuedUP.value,ContinuedUP.first]
  rw [hr,hz]
  exact he

/-- Exact actual full-W parity on the positive axis, derived by true
closed continuity from strict banks. No low-frequency amplitude premise. -/
theorem low_frequency_amplitude_fullW_positive_parity (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℝ} (hs : 0 < s) :
    ContinuedUP.fullW .polar ell hell σ (s:ℂ) = ContinuedUP.fullW .axial ell hell σ (s:ℂ) := by
  have hn := positive_parameter_nonresonant (s:ℂ) (by simpa using hs)
  have hd : 0 ≤ (damping (s:ℂ) σ).re := by simp [damping,speed,Complex.mul_re]
  have ht : Tendsto (strictApproach σ (s:ℂ)) atTop (𝓝[closedRayDamping σ] (s:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨strict_approach_tendsto σ (s:ℂ),Eventually.of_forall (fun n => ?_)⟩
    exact ContinuedUP.strict_subset_closed σ (strict_approach_mem hσ hd n)
  have hR := (PhysicalIncidence.fullW_closed_continuous_at .axial ell hell hσ hn.1 hd hn.2).tendsto.comp ht
  have hZ := (PhysicalIncidence.fullW_closed_continuous_at .polar ell hell hσ hn.1 hd hn.2).tendsto.comp ht
  have he : (fun n => ContinuedUP.fullW .polar ell hell σ (strictApproach σ (s:ℂ) n)) =
      (fun n => ContinuedUP.fullW .axial ell hell σ (strictApproach σ (s:ℂ) n)) := by
    funext n
    exact ActualBankDarboux.fullW_parity ell hell hσ (strict_approach_mem hσ hd n)
  change Tendsto (fun n => ContinuedUP.fullW .polar ell hell σ (strictApproach σ (s:ℂ) n)) atTop _ at hZ
  rw [he] at hZ
  exact tendsto_nhds_unique hZ hR

end RWZ
