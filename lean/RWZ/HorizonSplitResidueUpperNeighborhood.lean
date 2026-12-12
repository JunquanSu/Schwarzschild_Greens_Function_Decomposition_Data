import RWZ.HorizonSplitResidueUpperAnalytic

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- The other horizon resonances are half a unit apart. A fixed quarter-unit
disk, punctured only at N/2, clears the entire outgoing recurrence lattice. -/
theorem horizon_upper_pia_eventually_nonresonant (N : ℕ) :
    ∀ᶠ s in 𝓝[≠] ((N:ℂ)/2), HorizonNonresonant (-s) := by
  have hb : ∀ᶠ s in 𝓝[≠] ((N:ℂ)/2), s ∈ Metric.ball ((N:ℂ)/2) (1/4) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hb,self_mem_nhdsWithin] with s hs hsne
  intro m _ he
  have habs : |s.re-(N:ℝ)/2| < 1/4 := by
    have hh := lt_of_le_of_lt (Complex.abs_re_le_norm (s-(N:ℂ)/2))
      (show ‖s-(N:ℂ)/2‖ < 1/4 from by simpa only [Metric.mem_ball,dist_eq_norm] using hs)
    simpa using hh
  have hRe : (m:ℝ) = 2*s.re := by
    have hh := congrArg Complex.re he
    norm_num [Complex.mul_re] at hh
    linarith
  rcases lt_trichotomy m N with hm|hm|hm
  · have hnat : (m:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast hm
    have hh := (abs_lt.mp habs).1
    linarith
  · have hsne' : s ≠ (N:ℂ)/2 := hsne
    apply hsne'
    rw [hm] at he
    linear_combination -(1/2:ℂ)*he
  · have hnat : (N:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hh := (abs_lt.mp habs).2
    linarith

theorem horizon_upper_pia_domain {V : ℝ → ℝ} (N : ℕ) (hN : 0 < N)
    (hQ : potentialMass V < (N:ℝ)/2) : (N:ℂ)/2 ∈ complexHorizonDomain V := by
  constructor
  · simp; exact_mod_cast hN
  · simpa [norm_div] using hQ

theorem horizon_upper_pia_eventually_domain {V : ℝ → ℝ} (N : ℕ) (hN : 0 < N)
    (hQ : potentialMass V < (N:ℝ)/2) :
    ∀ᶠ s in 𝓝[≠] ((N:ℂ)/2), s ∈ complexHorizonDomain V :=
  nhdsWithin_le_nhds ((complex_horizon_domain_open V).mem_nhds (horizon_upper_pia_domain N hN hQ))

theorem horizon_upper_pia_eventually_above_mass (V : ℝ → ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ potentialMass V < (N:ℝ)/2 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*potentialMass V+1)
  filter_upwards [eventually_ge_atTop (M+1)] with N hN
  refine ⟨by omega,?_⟩
  have hMN : (M:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show M ≤ N by omega)
  linarith

end RWZ
