import RWZ.PIAExteriorLimit

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem exponential_window_scale_zero {d : ℝ} (hd : 0<d) :
    Tendsto (fun N : ℕ => (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun N : ℕ => (N:ℝ)*Real.exp (-d*(N:ℝ))) atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hnat.const_mul_atTop hd)).div_const d
    simp only [zero_div] at hh
    apply hh.congr'
    filter_upwards [] with N
    dsimp only [Function.comp_def]
    rw [pow_one]
    field_simp [hd.ne']
    ring
  simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hr

/-- Convergence of an ordinary improper integral forces its normalized
moving unit windows to tend to zero. This tests integrals, not point values. -/
theorem normalized_windows_zero_of_improper {f : ℝ → ℂ} {a d : ℝ} {l : ℂ}
    (ha : 0<a) (hd : 0<d) (hc : ContinuousOn f (Ioi 0))
    (hl : Tendsto (fun B : ℝ => ∫ ν in a..B,f ν) atTop (𝓝 l)) :
    Tendsto (fun N : ℕ => (((N:ℝ)*Real.exp (-d*(N:ℝ)):ℝ):ℂ)*
      ∫ ν in (N:ℝ)..((N:ℝ)+1),f ν) atTop (𝓝 0) := by
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnat1 := tendsto_atTop_add_const_right atTop (1:ℝ) hnat
  have hdiff := (hl.comp hnat1).sub (hl.comp hnat)
  have hw : Tendsto (fun N : ℕ => ∫ ν in (N:ℝ)..((N:ℝ)+1),f ν) atTop (𝓝 0) := by
    simp only [sub_self] at hdiff
    apply hdiff.congr'
    filter_upwards [hnat.eventually_ge_atTop (max 1 a)] with N hN
    have hNa : a≤(N:ℝ) := (le_max_right _ _).trans hN
    have hNp : 0<(N:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
    have hiA : IntervalIntegrable f volume a (N:ℝ) := by
      apply (hc.mono ?_).intervalIntegrable
      rw [uIcc_of_le hNa]
      intro ν hν
      exact ha.trans_le hν.1
    have hiN : IntervalIntegrable f volume (N:ℝ) ((N:ℝ)+1) := by
      apply (hc.mono ?_).intervalIntegrable
      rw [uIcc_of_le (by linarith)]
      intro ν hν
      exact hNp.trans_le hν.1
    have he := intervalIntegral.integral_add_adjacent_intervals hiA hiN
    change (∫ ν in a..((N:ℝ)+1),f ν)-(∫ ν in a..(N:ℝ),f ν)=
      ∫ ν in (N:ℝ)..((N:ℝ)+1),f ν
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using he.symm)
  simpa only [mul_zero] using (exponential_window_scale_zero hd).mul hw

end RWZ

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- CONDITIONAL actual PIA outside-front nonconvergence. The real-frequency
strength estimate is the only displayed physical asymptotic premise. -/
theorem pia_exterior_not_improper_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y d Cq ν0 a : ℝ} (hX : 0<X) (hY : 0<Y) (hd : 0<d) (hCq : 0≤Cq) (ha : 0<a)
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    ¬ ∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B,piaCutDensity p ell ν X Y (X+Y+d)) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  have hzero := normalized_windows_zero_of_improper ha hd
    (pia_density_continuous p ell hell hX hY (X+Y+d)) hl
  have hnonzero := pia_exterior_window_limit_given_strength p ell hell hX hY hd hCq hq
  have he := tendsto_nhds_unique hnonzero hzero
  exact pia_exterior_window_limit_nonzero p hd he

end RWZ.RightJost
