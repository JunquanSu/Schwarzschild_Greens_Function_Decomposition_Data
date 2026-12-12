import RWZ.ActualFiniteSpectralContour

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex ActualFiniteSpectralContour
open scoped Topology

/-- A right/left half rectangle of half-height h fits in the radius
2h ball about its cut center. This is geometry, not a regularity premise. -/
theorem cut_rectangle_norm_bound {σ h ν : ℝ} (hσ : σ=1 ∨ σ= -1) (hh : 0≤h)
    {k : ℂ} (hk : k∈cellRect σ 0 h (-ν-h) (-ν+h)) :
    ‖k-(-I*(ν:ℂ))‖≤2*h := by
  change k.re∈uIcc (σ*0) (σ*h) ∧ k.im∈uIcc (-ν-h) (-ν+h) at hk
  rw [uIcc_of_le (by linarith : -ν-h≤ -ν+h)] at hk
  have hre : |k.re|≤h := by
    rcases hσ with rfl|rfl
    · simp only [one_mul,uIcc_of_le hh] at hk
      exact abs_le.mpr ⟨by linarith [hk.1.1],hk.1.2⟩
    · simp only [neg_one_mul,neg_zero,uIcc_of_ge (neg_nonpos.mpr hh)] at hk
      exact abs_le.mpr ⟨hk.1.1,by linarith [hk.1.2]⟩
  have him : |k.im+ν|≤h := abs_le.mpr ⟨by linarith [hk.2.1],by linarith [hk.2.2]⟩
  calc
    _ ≤ |(k-(-I*(ν:ℂ))).re|+|(k-(-I*(ν:ℂ))).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |k.re|+|k.im+ν| := by simp [Complex.mul_re,Complex.mul_im]
    _ ≤ h+h := add_le_add hre him
    _ = _ := by ring

/-- The actual automatic finite set discharges source-W and local
analyticity. At every admissible regular cut point the two safe closed
half rectangles and their annular clearance are DERIVED. -/
theorem actual_cut_restoration_geometry (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) {ν : ℝ}
    (hεν : P.ε<ν) (hνR : ν<P.R) (hF : -I*(ν:ℂ)∉P.F) :
    ∃ h : ℝ,0<h ∧ P.ε<ν-h ∧ ν+h<P.R ∧
      ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
        AnalyticOnNhd ℂ (integrand p ell hell σ T X Y)
          (cellRect σ 0 h (-ν-h) (-ν+h)) := by
  let k0 : ℂ := -I*(ν:ℂ)
  have hk : k0.re=0 ∧ k0.im= -ν := by simp [k0,Complex.mul_re,Complex.mul_im]
  have hν : 0<ν := P.ε_pos.trans hεν
  have hc : 0<c := P.ε_pos.trans P.ε_c
  have ho : k0∈outerBox P.R c := by
    change k0.re∈Icc (-P.R) P.R ∧ k0.im∈Icc (-P.R) c
    rw [hk.1,hk.2]
    exact ⟨⟨by linarith [P.R_pos],P.R_pos.le⟩,⟨by linarith,by linarith⟩⟩
  have hi : k0∉originBox P.ε := by
    intro hh
    have hh' := hh.2
    rw [hk.2,abs_neg,abs_of_pos hν] at hh'
    linarith
  have ha (σ : ℝ) (hσ : σ=1 ∨ σ= -1) : AnalyticAt ℂ (integrand p ell hell σ T X Y) k0 :=
    actual_integrand_analytic p ell hell hσ T X Y
      (actual_regular_off_finite_set ell hell P.exact_set p hσ (by rw [hk.1];simp) ho hi hF)
  obtain ⟨dp,hdp,hp⟩ := (ha 1 (Or.inl rfl)).exists_ball_analyticOnNhd
  obtain ⟨dm,hdm,hm⟩ := (ha (-1) (Or.inr rfl)).exists_ball_analyticOnNhd
  let d := min dp (min dm (min (ν-P.ε) (P.R-ν)))
  have hd : 0<d := lt_min hdp (lt_min hdm (lt_min (sub_pos.mpr hεν) (sub_pos.mpr hνR)))
  have hdp' : d≤dp := min_le_left _ _
  have hdm' : d≤dm := (min_le_right _ _).trans (min_le_left _ _)
  have he' : d≤ν-P.ε := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hR' : d≤P.R-ν := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨d/4,by positivity,by linarith,by linarith,?_⟩
  intro σ hσ k hmem
  have hn := cut_rectangle_norm_bound hσ (by positivity : 0≤d/4) hmem
  have hb : k∈ball k0 d := by
    rw [mem_ball,dist_eq_norm]
    exact hn.trans_lt (by linarith)
  rcases hσ with rfl|rfl
  · exact hp k ((ball_subset_ball hdp') hb)
  · exact hm k ((ball_subset_ball hdm') hb)

end RWZ.SpectralContourCompletion
