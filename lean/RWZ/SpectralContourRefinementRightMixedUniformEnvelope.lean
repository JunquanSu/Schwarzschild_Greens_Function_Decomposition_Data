import RWZ.RightReflectedArcCoefficients

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ExteriorJost
open scoped Topology

/-- Actual physical vertical unit bounds at EVERY sufficiently large
frequency, not only on a prescribed circle. Constants are automatic masses. -/
theorem actual_envelope_uniform (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (X : ℝ) (hX : 0<X) :
    ∃ B K : ℝ,0<B ∧ 0≤K ∧ ∀ s : ℂ,1≤‖s‖ → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      0≤(damping s σ).re → ‖rightDirectArcEnvelope p ell σ s X‖≤B ∧
        ‖rightDirectArcEnvelope p ell σ s X-1‖≤K/‖s‖ := by
  let M:=rightDirectArcMass p ell X
  let B:=Real.exp M
  have hM : 0≤M := right_direct_arc_mass_nonnegative p ell X
  refine ⟨B,B*M,Real.exp_pos _,by positivity,?_⟩
  intro s hn σ hσ hd
  have hsn : 0<‖s‖ := lt_of_lt_of_le zero_lt_one hn
  have hs : s≠0 := norm_pos_iff.mp hsn
  have hi := ray_potential_integrable p ell hell hX hσ
  have hc := ray_potential_continuous p ell hell hX σ
  have hm : mass (rayPotential p ell X σ)≤M := right_direct_arc_mass_bound p ell X hσ
  have hcost : mass (rayPotential p ell X σ)/‖damping s σ‖≤M := by
    rw [damping_norm s hσ]
    exact (div_le_div_of_nonneg_right hm hsn.le).trans
      ((div_le_iff₀ hsn).mpr (le_mul_of_one_le_right hM hn))
  have he : Real.exp (mass (rayPotential p ell X σ)/‖damping s σ‖)≤B := Real.exp_le_exp.mpr hcost
  refine ⟨(envelope_uniform_bound hd (damping_ne_zero hs hσ) hi hc 0).trans he,?_⟩
  apply (envelope_error hd (damping_ne_zero hs hσ) hi hc 0).trans
  rw [damping_norm s hσ]
  calc
    _ ≤ (B/‖s‖)*M := mul_le_mul
      (div_le_div_of_nonneg_right (by simpa only [damping_norm s hσ] using he) hsn.le)
      ((partial_le hi 0).trans hm) (partial_nonneg _ _) (by positivity)
    _ = _ := by ring

/-- Actual SAME vertical value and first-row errors, all norms>=1 and
both closed banks. This is derived from actual flux, not an error premise. -/
theorem actual_vertical_rows_uniform (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a : ℝ) (ha : 0<a) :
    ∃ B K : ℝ,0<B ∧ 0≤K ∧ ∀ s : ℂ,1≤‖s‖ → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      0≤(damping s σ).re →
      ‖rightDirectArcEnvelope p ell σ s a‖≤B ∧
      ‖rightDirectArcEnvelope p ell σ s a-1‖≤K/‖s‖ ∧
      ‖rightReflectedArcV1 p ell σ s a-1‖≤2*K/‖s‖ ∧
      ‖rightReflectedArcV1 p ell σ s a‖≤B+K := by
  obtain ⟨D,L,hD,hL,hval⟩ := actual_envelope_uniform p ell hell a ha
  let M:=rightDirectArcMass p ell a
  let B:=Real.exp M
  let K:=L+B*M
  have hM : 0≤M := right_direct_arc_mass_nonnegative p ell a
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨max D B,K,lt_max_of_lt_left hD,hK,?_⟩
  intro s hn σ hσ hd
  have hsn : 0<‖s‖ := lt_of_lt_of_le zero_lt_one hn
  have hs : s≠0 := norm_pos_iff.mp hsn
  have hf := hval s hn σ hσ hd
  have hi := ray_potential_integrable p ell hell ha hσ
  have hc := ray_potential_continuous p ell hell ha σ
  have hm : mass (rayPotential p ell a σ)≤M := right_direct_arc_mass_bound p ell a hσ
  have he : Real.exp (mass (rayPotential p ell a σ)/‖damping s σ‖)≤B := by
    apply Real.exp_le_exp.mpr
    rw [damping_norm s hσ]
    exact (div_le_div_of_nonneg_right hm hsn.le).trans
      ((div_le_iff₀ hsn).mpr (le_mul_of_one_le_right hM hn))
  have hflux : ‖flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ‖≤B*M/‖s‖ := by
    rw [norm_div,damping_norm s hσ]
    exact div_le_div_of_nonneg_right ((flux_bound hd (damping_ne_zero hs hσ) hi hc 0).trans
      (mul_le_mul he ((partial_le hi 0).trans hm) (partial_nonneg _ _) (Real.exp_pos _).le)) hsn.le
  have hL' : L≤K := le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hM)
  have hBM : B*M≤K := by dsimp [K];linarith
  have herr : ‖rightReflectedArcV1 p ell σ s a-1‖≤2*K/‖s‖ := by
    unfold rightReflectedArcV1
    rw [show rightDirectArcEnvelope p ell σ s a+flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ-1=
      (rightDirectArcEnvelope p ell σ s a-1)+flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ by ring]
    apply (norm_add_le _ _).trans
    have h1 := div_le_div_of_nonneg_right hL' hsn.le
    have h2 := div_le_div_of_nonneg_right hBM hsn.le
    calc
      _ ≤ L/‖s‖+(B*M)/‖s‖ := add_le_add hf.2 hflux
      _ ≤ K/‖s‖+K/‖s‖ := add_le_add h1 h2
      _ = _ := by ring
  refine ⟨hf.1.trans (le_max_left _ _),hf.2.trans (div_le_div_of_nonneg_right hL' hsn.le),herr,?_⟩
  unfold rightReflectedArcV1
  apply (norm_add_le _ _).trans
  have hdiv : B*M/‖s‖≤K := (div_le_iff₀ hsn).mpr (hBM.trans (le_mul_of_one_le_right hK hn))
  linarith [hf.1.trans (le_max_left D B),hflux]

end RWZ.SpectralContourRefinement.RightMixed
