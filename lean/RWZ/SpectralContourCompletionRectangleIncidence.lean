import RWZ.SpectralContourCompletionRectangleFrequency

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric ExteriorJost PhysicalIncidenceProjector
open scoped Topology ComplexConjugate

theorem rectangle_frequency_from_k (n : ℕ) {k : ℂ} (hi : k.im≤0)
    (hside : |k.re|=goodRadius n ∨ k.im= -goodRadius n) : RectangleFrequency n (-I*k) := by
  constructor
  · simpa [Complex.mul_re] using hi
  · simpa [Complex.mul_re,Complex.mul_im,abs_neg] using hside

theorem rectangle_value_actual (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) {k : ℂ} (hr : 0≤k.re) (hi : k.im≤0)
    (hside : |k.re|=goodRadius n ∨ k.im= -goodRadius n) :
    RegularizedIncidenceQuadrant.value p ell hell k=
      factor (-I*k)*PhysicalIncidence.Ainc p ell hell 1 (-I*k) := by
  have hs := rectangle_frequency_from_k n hi hside
  rw [RegularizedIncidenceQuadrant.value,
    RegularizedIncidenceQuadrant.valueS_eq_raw_nonresonant p ell hell
      (by simpa [Complex.mul_im] using neg_nonpos.mpr hr)
      (rectangle_frequency_nonzero n hs) (rectangle_frequency_nonresonant n hs).1]
  rfl

/-- True physical incidence lower bound on the right rectangular
boundary. Whole-quadrant matching is consumed, not assumed by the caller. -/
theorem rectangle_plus_incidence (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,1≤A ∧ ∀ (n : ℕ) (k : ℂ),0≤k.re → k.im≤0 →
      (|k.re|=goodRadius n ∨ k.im= -goodRadius n) → A≤goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc p ell hell 1 (-I*k)‖ := by
  obtain ⟨a,ha,hquarter⟩ := actual_RWZ_quadrant_quarter p ell hell
  let A := max a (Real.log 12/(4*Real.pi))
  refine ⟨A,ha.trans (le_max_left _ _),?_⟩
  intro n k hr hi hside hlarge
  have hs := rectangle_frequency_from_k n hi hside
  have hnorm : a≤‖k‖ := by
    have hn := rectangle_frequency_norm n hs
    have hk : ‖-I*k‖=‖k‖ := by simp [norm_mul]
    rw [hk] at hn
    exact ((le_max_left _ _).trans hlarge).trans hn
  have hfit := hquarter k hr hi hnorm
  rw [RegularizedIncidenceQuadrant.error,rectangle_value_actual p ell hell n hr hi hside] at hfit
  have hpoint : k=(k.re:ℂ)-I*((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp
  have hgeo : k.re=goodRadius n ∨ -k.im=goodRadius n := by
    rcases hside with hx|hy
    · exact Or.inl (by rwa [abs_of_nonneg hr] at hx)
    · exact Or.inr (by linarith)
  have hmodel := rectangle_model_separation n hgeo ((le_max_right _ _).trans hlarge)
  rw [←hpoint] at hmodel
  let F := factor (-I*k)*PhysicalIncidence.Ainc p ell hell 1 (-I*k)
  have hF : 1/2≤‖F‖ := by
    have ht := norm_sub_le F (F-incidenceModel k)
    simp only [sub_sub_cancel] at ht
    linarith
  have hfac : ‖factor (-I*k)‖≤2 := by
    apply RegularizedIncidenceQuadrant.factor_norm_le_two
    simpa [Complex.mul_im] using neg_nonpos.mpr hr
  have hprod : ‖F‖≤2*‖PhysicalIncidence.Ainc p ell hell 1 (-I*k)‖ := by
    dsimp [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  linarith

/-- Both literal banks, with actual conjugacy on the opposite side.
The lower bound is not replaced by a totalized inverse-only assertion. -/
theorem rectangle_incidence (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,1≤A ∧ ∀ (n : ℕ) (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → (|k.re|=goodRadius n ∨ k.im= -goodRadius n) →
      A≤goodRadius n → 1/4≤‖PhysicalIncidence.Ainc p ell hell σ (-I*k)‖ ∧
      PhysicalIncidence.Ainc p ell hell σ (-I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc p ell hell σ (-I*k))⁻¹‖≤4 := by
  obtain ⟨A,hA,hplus⟩ := rectangle_plus_incidence p ell hell
  have hright (n : ℕ) (k : ℂ) (hr : 0≤k.re) (hi : k.im≤0)
      (hside : |k.re|=goodRadius n ∨ k.im= -goodRadius n) (hlarge : A≤goodRadius n) :
      1/4≤‖PhysicalIncidence.Ainc p ell hell 1 (-I*k)‖ ∧
      PhysicalIncidence.Ainc p ell hell 1 (-I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc p ell hell 1 (-I*k))⁻¹‖≤4 := by
    have hb := hplus n k hr hi hside hlarge
    have hp : 0<‖PhysicalIncidence.Ainc p ell hell 1 (-I*k)‖ := lt_of_lt_of_le (by norm_num) hb
    refine ⟨hb,norm_pos_iff.mp hp,?_⟩
    rw [norm_inv]
    exact (inv_le_comm₀ hp (by norm_num)).mpr (by norm_num at hb ⊢;linarith)
  refine ⟨A,hA,?_⟩
  intro n σ k hσ hi hr hside hlarge
  rcases hσ with rfl|rfl
  · exact hright n k (by simpa using hr) hi hside hlarge
  · let z : ℂ := -conj k
    have hzre : 0≤z.re := by simpa [z] using hr
    have hzim : z.im≤0 := by simpa [z] using hi
    have hzside : |z.re|=goodRadius n ∨ z.im= -goodRadius n := by simpa [z,abs_neg] using hside
    have hh := hright n z hzre hzim hzside hlarge
    have hs0 := rectangle_frequency_nonzero n (rectangle_frequency_from_k n hzim hzside)
    have hd : 0≤(damping (-I*z) 1).re := by
      rw [RegularizedIncidenceQuadrant.damping_plus]
      simpa [Complex.mul_im] using hzre
    have hc := PhysicalIncidenceN1.incidence_conjugate p ell hell hs0 hd
    have hmap : conj (-I*z)= -I*k := by simp [z]
    rw [hmap] at hc
    rw [hc]
    simpa only [norm_inv,Complex.norm_conj,map_ne_zero] using hh

end RWZ.SpectralContourCompletion
