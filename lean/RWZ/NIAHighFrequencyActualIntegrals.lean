import RWZ.NIAHighFrequencyContinuity

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel MeasureTheory
open scoped Topology ComplexConjugate

/-- Actual RW remainder is integrable for every fixed T>=|X|+|Y|.
Its bound, measurability and physical lattice-germ cutoff are constructed;
no remainder or regular-frequency-only matching estimate is an input. -/
theorem actual_rw_high_remainder_integrable (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : spatialBudget X Y≤T) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn (fun ν => actualTimeDensity .axial ell hell ν X Y T-
      dominantTimeModel .axial ν X Y T) (Ioi a) := by
  obtain ⟨νr,C,hνr,hC,hr⟩ := actual_rw_density_rate ell hell hX hY
  obtain ⟨νc,hνc,hc⟩ := actual_rw_density_continuous ell hell X Y T
  obtain ⟨νp,hνp,hp⟩ := actual_rw_regular_density_physical ell hell
  let a := max νr (max νc (max νp 1))
  have ha : 0<a := hνr.trans_le (le_max_left _ _)
  have hca : νc≤a := (le_max_left νc (max νp 1)).trans (le_max_right νr _)
  have hsub : Ioi a⊆Ioi νc := fun _ hν => hca.trans_lt hν
  have hm := ((hc.mono hsub).sub ((dominant_time_model_continuous .axial X Y T).mono
    (fun _ hν => ha.trans hν))).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
  refine ⟨a,ha,remainder_integrable_from_bound (C:=C) ha hm ?_⟩
  intro ν hν
  have hνr' : νr≤ν := (le_max_left _ _).trans hν
  have hνp' : 0<ν := ha.trans_le hν
  have he := hr ν hνr' T
  have hexp : Real.exp (-ν*(T-spatialBudget X Y))≤1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hνp',hT])
  exact he.trans (mul_le_of_le_one_right (by positivity) hexp)

/-- ACTUAL high-frequency ordinary NIA endpoint, all six strict spatial
orderings. The cutoff is positive and constructed; no origin assertion. -/
theorem actual_rw_endpoint_integral (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃ a : ℝ, 0<a ∧
      (∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,
        actualTimeDensity .axial ell hell ν X Y (spatialBudget X Y)) atTop (𝓝 l)) ∧
      ¬ IntegrableOn (fun ν => actualTimeDensity .axial ell hell ν X Y (spatialBudget X Y)) (Ioi a) := by
  obtain ⟨a,ha,hr⟩ := actual_rw_high_remainder_integrable ell hell hX hY (T:=spatialBudget X Y) le_rfl
  exact ⟨a,ha,endpoint_integral_stable .axial X Y ha hr⟩

theorem actual_rw_strict_integral (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : X≠0) (hY : Y≠0) (hT : spatialBudget X Y<T) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn (fun ν => actualTimeDensity .axial ell hell ν X Y T) (Ioi a) := by
  obtain ⟨a,ha,hr⟩ := actual_rw_high_remainder_integrable ell hell hX hY hT.le
  exact ⟨a,ha,strict_integral_stable .axial ha hT hr⟩

end RWZ.NIAHighFrequency
