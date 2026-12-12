import RWZ.LowFrequencyBranchFirstUniformPrimitive

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter
open scoped Topology

theorem continuous_polynomial_bound (p : ℕ) {f : ℝ→ℂ} (hf : Continuous f) {D : ℝ}
    (he : ∀ᶠ u : ℝ in atTop,‖f u‖≤D*(1+u)^p) :
    ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ‖f u‖≤C*(1+u)^p := by
  let g := fun u : ℝ => f u/(((1+|u|:ℝ):ℂ)^p)
  have hden (u : ℝ) : (((1+|u|:ℝ):ℂ)^p)≠0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  have hg : Continuous g := hf.div
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_abs)).pow p) hden
  have hge : ∀ᶠ u : ℝ in atTop,‖g u‖≤D := by
    filter_upwards [he,eventually_ge_atTop (0:ℝ)] with u hu hu0
    dsimp [g]
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : (0:ℝ)<1+|u|),abs_of_nonneg hu0]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<(1+u)^p)).mpr hu
  obtain ⟨C,hC,hbound⟩ := continuous_tail_bound hg hge
  refine ⟨C,hC,fun u hu => ?_⟩
  have hh := hbound u hu
  dsimp [g] at hh
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<1+|u|),abs_of_nonneg hu] at hh
  exact (div_le_iff₀ (by positivity : (0:ℝ)<(1+u)^p)).mp hh

/-- Actual B/C anchor coefficients on the complete positive ray,
with the exact powers needed to cancel the actual primitive tails. -/
theorem actual_anchor_ray_growth (ell : ℕ) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ CB CC : ℝ,0<CB ∧ 0<CC ∧ ∀ t : ℝ,0≤t →
      ‖radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))-
        radialPrimitive (2*ell) 0‖≤CB*(1+t)^(2*ell+1) ∧
      ‖SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))-
        SpatialForcing.radialLogPrimitive (2*ell) 0‖≤CC*(1+t)^(2*ell+2) := by
  let Z := fun t : ℝ => exteriorRayPoint A 0 σ t
  let B := fun t : ℝ => radialPrimitive (2*ell) (exteriorAnalyticRho (Z t))-radialPrimitive (2*ell) 0
  let C := fun t : ℝ => SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho (Z t))-
    SpatialForcing.radialLogPrimitive (2*ell) 0
  have hZ (t : ℝ) : Z t∈exteriorAnalyticDomain := Or.inl (by
    change 0<(Z t).re
    simpa only [Z,exterior_ray_re,zero_mul,add_zero] using hA)
  have hBc : Continuous B := continuous_iff_continuousAt.mpr (fun t =>
    ((low_frequency_amplitude_vertical_comp_derivative A σ t
      (actual_primitive_spatial_derivative ell (hZ t))).sub_const _).continuousAt)
  have hCc : Continuous C := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hi := exterior_analytic_inverse (Z t) (hZ t)
    have hd := (SpatialForcing.radial_log_primitive_derivative (2*ell) hi.1).comp (Z t)
      (low_frequency_amplitude_sheet_rho_derivative (Z t) (hZ t))
    exact ((low_frequency_amplitude_vertical_comp_derivative A σ t hd).sub_const _).continuousAt
  obtain ⟨cR,CR,hcR,hCR,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨DB,DC,hDB,hDC,hgrowth⟩ := SeedBasis.actual_anchor_polynomial_growth (2*ell)
  have he : ∀ᶠ t : ℝ in atTop,
      ‖B t‖≤(DB*CR^(2*ell+1))*(1+t)^(2*ell+1) ∧
      ‖C t‖≤(DC*CR^(2*ell+2))*(1+t)^(2*ell+2) := by
    filter_upwards [eventually_ge_atTop (max (2/cR) 0)] with t ht
    have ht0 : 0≤t := (le_max_right _ _).trans ht
    have him : |(Z t).im|=t := by
      rcases hσ with rfl|rfl <;> simp only [Z,exterior_ray_im,one_mul,neg_one_mul,abs_neg,abs_of_nonneg ht0]
    have hg := hgeom (Z t) (by simp only [Z,exterior_ray_re,zero_mul,add_zero])
    rw [him] at hg
    have htc : 2/cR≤t := (le_max_left _ _).trans ht
    have hr2 : 2≤‖exteriorAnalyticRho (Z t)‖ := by
      have hm := (div_le_iff₀ hcR).mp htc
      nlinarith [hg.1]
    constructor
    · exact (hgrowth _ hr2).1.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hg.2 (2*ell+1)) hDB.le).trans_eq (by rw [mul_pow];ring))
    · exact (hgrowth _ hr2).2.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hg.2 (2*ell+2)) hDC.le).trans_eq (by rw [mul_pow];ring))
  obtain ⟨CB,hCB,hBb⟩ := continuous_polynomial_bound (2*ell+1) hBc (he.mono (fun _ h => h.1))
  obtain ⟨CC,hCC,hCb⟩ := continuous_polynomial_bound (2*ell+2) hCc (he.mono (fun _ h => h.2))
  exact ⟨CB,CC,hCB,hCC,fun t ht => ⟨hBb t ht,hCb t ht⟩⟩

end RWZ.LowFrequencyBranchFirst.Uniform
