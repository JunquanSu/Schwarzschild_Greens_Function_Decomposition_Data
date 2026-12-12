import RWZ.NIAHighFrequencyBothPhysical

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel MeasureTheory
open scoped Topology ComplexConjugate

theorem actual_high_remainder_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : spatialBudget X Y≤T) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn (fun ν => actualTimeDensity p ell hell ν X Y T-
      dominantTimeModel p ν X Y T) (Ioi a) := by
  obtain ⟨νr,C,hνr,hC,hr⟩ := actual_density_rate p ell hell hX hY
  obtain ⟨νc,hνc,hc⟩ := actual_density_continuous p ell hell X Y T
  obtain ⟨νp,hνp,hp⟩ := actual_regular_density_physical p ell hell
  let a := max νr (max νc (max νp 1))
  have ha : 0<a := hνr.trans_le (le_max_left _ _)
  have hca : νc≤a := (le_max_left νc (max νp 1)).trans (le_max_right νr _)
  have hsub : Ioi a⊆Ioi νc := fun _ hν => hca.trans_lt hν
  have hm := ((hc.mono hsub).sub ((dominant_time_model_continuous p X Y T).mono
    (fun _ hν => ha.trans hν))).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
  refine ⟨a,ha,remainder_integrable_from_bound (C:=C) ha hm ?_⟩
  intro ν hν
  have hνr' : νr≤ν := (le_max_left _ _).trans hν
  have hνp' : 0<ν := ha.trans_le hν
  have he := hr ν hνr' T
  have hexp : Real.exp (-ν*(T-spatialBudget X Y))≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hνp',hT])
  exact he.trans (mul_le_of_le_one_right (by positivity) hexp)


/-- ACTUAL BOTH-parity strict late ordinary cut tail is ABSOLUTELY
integrable from a constructed positive cutoff. No physical-rate premise. -/
theorem actual_strict_integral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : spatialBudget X Y<T) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn (fun ν => actualTimeDensity p ell hell ν X Y T) (Ioi a) := by
  obtain ⟨a,ha,hr⟩ := actual_high_remainder_integrable p ell hell hX hY hT.le
  exact ⟨a,ha,strict_integral_stable p ha hT hr⟩

end RWZ.NIAHighFrequency
