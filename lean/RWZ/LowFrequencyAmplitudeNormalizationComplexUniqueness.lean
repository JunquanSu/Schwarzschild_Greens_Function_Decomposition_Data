import RWZ.LowFrequencyAmplitudeNormalizationComplexAnchor

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Half-ray linear uniqueness. Continuity on each finite interval is
derived from the two genuine derivatives; no opposite-ray regularity is
required. The physical consumer supplies its actual coefficient and rows. -/
theorem low_frequency_amplitude_normalization_complex_zero_unique {a b : ℝ → ℂ}
    (ha : Continuous a) (hb : Continuous b) {f : ℝ → RadialState}
    (hd : ∀ t : ℝ, 0≤t → HasDerivAt f (a t*(f t).2,b t*(f t).1) t)
    (hf : f 0=0) {T : ℝ} (hT : 0≤T) : f T=0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).bddAbove_image (ha.norm.max hb.norm).continuousOn
  let C := max B 0
  let v := fun t : ℝ => fun q : RadialState => (a t*q.2,b t*q.1)
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith ⟨C,le_max_right B 0⟩ (v t) univ := by
    intro t ht
    have h := hB ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩
    exact (low_frequency_amplitude_two_linear_lipschitz (le_max_right B 0)
      ((le_max_left _ _).trans (h.trans (le_max_left B 0)))
      ((le_max_right _ _).trans (h.trans (le_max_left B 0)))).lipschitzOnWith
  have hc : ContinuousOn f (Icc 0 T) := fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
  have he := ODE_solution_unique_of_mem_Icc_right (v:=v) hv hc
    (fun t ht => (hd t ht.1).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (0:RadialState)) (Icc 0 T))
    (fun t _ => by simpa [v] using (hasDerivAt_const t (0:RadialState)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hf
  exact he ⟨hT,le_rfl⟩

end RWZ
