import RWZ.SpectralContourCompletionASGeometry

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

theorem actual_as_bank_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => asArcDensity p ell hell σ T X Y r θ) volume
        (angleStart σ) (angleEnd σ)) ∧
    Tendsto (fun r : ℝ => asBankArc p ell hell σ T X Y r) (𝓝[>] 0)
      (𝓝 (-(Real.pi:ℂ)*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y)) := by
  obtain ⟨d,hd,hae⟩ := actual_as_arc_density_ae p ell hell hσ T X Y
  obtain ⟨⟨δ,hδ,hint⟩,hlim⟩ := analytic_arc_numerator_limit
    (as_numerator_analytic p ell hell hσ T X Y) (angleStart σ) (angleEnd σ)
  let R := min d δ
  have hR : 0<R := lt_min hd hδ
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,0<r ∧ r<R := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with r hr hrr
    exact ⟨hr,hrr⟩
  have hcenter : (((angleEnd σ-angleStart σ:ℝ):ℂ)*
      (I*asNumerator p ell σ T X Y (kStar ell)))=
        -(Real.pi:ℂ)*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y := by
    rw [angle_width,as_numerator_at_star p ell hell hσ T X Y]
    have hi : (I:ℂ)*I= -1 := by norm_num
    calc
      _ = ((Real.pi:ℂ)*(I*I))*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y := by ring
      _ = _ := by rw [hi];ring
  rw [hcenter] at hlim
  refine ⟨⟨R,hR,?_⟩,?_⟩
  · intro r hr hrr
    exact (hint r hr (hrr.trans_le (min_le_right _ _))).congr
      (hae r hr (hrr.trans_le (min_le_left _ _))).symm
  · apply hlim.congr'
    filter_upwards [hsmall] with r hr
    exact (intervalIntegral.integral_congr_ae_restrict
      (hae r hr.1 (hr.2.trans_le (min_le_left _ _)))).symm

/-- The literal CCW exclusion detour uses the right bank once and
the left bank once. Its pole is counted ONCE. Both ordinary finite-angle
Bochner integrals are genuine; no pole/contact/overlap premise is input. -/
theorem actual_as_exclusion_detour (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => asArcDensity p ell hell 1 T X Y r θ) volume
        (angleStart 1) (angleEnd 1) ∧
      IntervalIntegrable (fun θ => asArcDensity p ell hell (-1) T X Y r θ) volume
        (angleStart (-1)) (angleEnd (-1))) ∧
    Tendsto (fun r : ℝ => asBankArc p ell hell 1 T X Y r+asBankArc p ell hell (-1) T X Y r)
      (𝓝[>] 0) (𝓝 (-2*(Real.pi:ℂ)*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y)) := by
  obtain ⟨⟨dp,hdp,hp⟩,hlp⟩ := actual_as_bank_arc p ell hell (Or.inl rfl) T X Y
  obtain ⟨⟨dm,hdm,hm⟩,hlm⟩ := actual_as_bank_arc p ell hell (Or.inr rfl) T X Y
  refine ⟨⟨min dp dm,lt_min hdp hdm,fun r hr hrr =>
    ⟨hp r hr (hrr.trans_le (min_le_left _ _)),hm r hr (hrr.trans_le (min_le_right _ _))⟩⟩,?_⟩
  have h := hlp.add hlm
  convert h using 1
  ring

theorem actual_RW_AS_detour_zero (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun r : ℝ => asBankArc .axial ell hell 1 T X Y r+asBankArc .axial ell hell (-1) T X Y r)
      (𝓝[>] 0) (𝓝 0) := by
  simpa [asResidueS] using (actual_as_exclusion_detour .axial ell hell T X Y).2

theorem actual_Z_AS_detour (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun r : ℝ => asBankArc .polar ell hell 1 T X Y r+asBankArc .polar ell hell (-1) T X Y r)
      (𝓝[>] 0) (𝓝 (-2*(Real.pi:ℂ)*Complex.exp (waeAS ell*(T:ℂ))*waeZResidue ell X Y)) := by
  simpa only [asResidueS,reduceCtorEq,if_false] using (actual_as_exclusion_detour .polar ell hell T X Y).2

/-- Solving the clockwise lower-boundary equation divides the CCW
exclusion contribution by -2pi. The genuine polar AS term survives. -/
theorem actual_Z_AS_spectral_contribution (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun r : ℝ => -(asBankArc .polar ell hell 1 T X Y r+
      asBankArc .polar ell hell (-1) T X Y r)/(2*(Real.pi:ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.exp (waeAS ell*(T:ℂ))*waeZResidue ell X Y)) := by
  have h := (actual_Z_AS_detour ell hell T X Y).neg.div_const (2*(Real.pi:ℂ))
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  convert h using 1
  field_simp [hp]
  ring

theorem actual_Z_AS_spectral_contribution_nonzero (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Complex.exp (waeAS ell*(T:ℂ))*waeZResidue ell X Y≠0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (wae_polar_residue_nonzero ell hell X Y)

end RWZ.SpectralContourCompletion
