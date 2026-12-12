import RWZ.LowFrequencyBranchFirstMatchedNear

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter MeasureTheory
open scoped Topology

theorem ordinary_tail_split {f : ℝ→ℂ} {t T : ℝ} (htT : t≤T)
    (hf : IntegrableOn f (Ioi t)) :
    (∫ u : ℝ in Ioi t,f u)=(∫ u in t..T,f u)+∫ u : ℝ in Ioi T,f u := by
  have hd : Disjoint (Ioc t T) (Ioi T) := by
    exact disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge h1.2) h2)
  have h1 := hf.mono_set (show Ioc t T ⊆ Ioi t from fun _ h => h.1)
  have h2 := hf.mono_set (show Ioi T ⊆ Ioi t from fun _ h => htT.trans_lt h)
  rw [intervalIntegral.integral_of_le htT,←Set.Ioc_union_Ioi_eq_Ioi htT]
  exact setIntegral_union hd measurableSet_Ioi h1 h2

theorem actual_zero_profile_density_continuous (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    Continuous (Forcing.zeroProfileDensity ell 0 A σ t) := by
  exact (((low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA).1 t).mul
    (low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA)).mul
      (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ)

/-- Ordinary zero-frequency tail integrability follows from its proved
far tail and actual finite continuity. No value of a nonintegrable
Bochner integral is used in the matching identity. -/
theorem actual_zero_profile_tail_integrable (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    IntegrableOn (Forcing.zeroProfileDensity ell 0 A σ t) (Ioi t) := by
  obtain ⟨U,_hU,htU,hUtail⟩ := ZeroTail.actual_zero_tail_identity ell hell hA hσ t
  have hc : IntervalIntegrable (Forcing.zeroProfileDensity ell 0 A σ t) volume t U :=
    (actual_zero_profile_density_continuous ell hell hA hσ t).intervalIntegrable t U
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le htU).mp hc
  have h2 : IntegrableOn (Forcing.zeroProfileDensity ell 0 A σ t) (Ioi U) :=
    (hUtail U le_rfl).1
  simpa only [Set.Ioc_union_Ioi_eq_Ioi htU] using h1.union h2

noncomputable def actualForcing (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  (∫ u : ℝ in Ioi t,Forcing.zeroProfileDensity ell ν A σ t u)-
    ∫ u : ℝ in Ioi t,Forcing.zeroProfileDensity ell 0 A σ t u

/-- Exact ordinary near/far decomposition of the same actual operator
difference against E0. The moving matching radius introduces no new
solution or frequency-derivative premise. -/
theorem actual_forcing_matching_split (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    ∀ᶠ R : ℝ in atTop,
      actualForcing ell (frequency R) A σ t=
        nearDifference ell A σ t R+nonzeroFar ell A σ t R-zeroFar ell A σ t R := by
  filter_upwards [Far.cubic_frequency_tendsto.eventually
    (Forcing.actual_zero_profile_forcing_tails_integrable ell hell hA hσ ht),
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hν hT
  have hn : IntegrableOn (Forcing.zeroProfileDensity ell (frequency R) A σ t) (Ioi t) :=
    (hν t le_rfl).1
  have hz := actual_zero_profile_tail_integrable ell hell hA hσ t
  have hnI : IntervalIntegrable (Forcing.zeroProfileDensity ell (frequency R) A σ t) volume t (R^2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hn.mono_set (show Ioc t (R^2) ⊆ Ioi t from fun _ h => h.1))
  have hzI : IntervalIntegrable (Forcing.zeroProfileDensity ell 0 A σ t) volume t (R^2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hz.mono_set (show Ioc t (R^2) ⊆ Ioi t from fun _ h => h.1))
  unfold actualForcing nearDifference nonzeroFar zeroFar
  rw [ordinary_tail_split hT hn,ordinary_tail_split hT hz,
    intervalIntegral.integral_sub hnI hzI]
  simp only [Forcing.zeroProfileDensity]
  ring

end RWZ.LowFrequencyBranchFirst.Matched
