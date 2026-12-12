import RWZ.LowFrequencyAmplitudeBankZeroResponseBounds

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroResponseHScale (ell : ℕ) (Z : ℂ) : ℂ :=
  StaticHorizonComplex.value ell Z/(exteriorAnalyticRho Z)^(ell+1)

noncomputable def lowFrequencyAmplitudeZeroResponseVScale (ell : ℕ) (Z : ℂ) : ℂ :=
  (exteriorAnalyticRho Z)^ell*StaticInfinityComplex.value ell Z

private theorem scale_algebra (a b r s H J U V c k : ℂ)
    (ha : a≠0) (hb : b≠0) (hr : r≠0) (hs : s≠0) (hc : c≠0) (_hk : k≠0) :
    ((H*V-U*J)/k)*(c/b)/(c/a)=
      ((H/(a*r))*(b*V)*r*(a/b)*(a/b)-(a*U)*(J/(b*s))*s)/k := by
  have hratio : (c/b)/(c/a)=a/b := by
    calc
      _ = (c*c⁻¹)*(a/b) := by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring
      _ = _ := by rw [mul_inv_cancel₀ hc,one_mul]
  have hfirst : (H/(a*r))*(b*V)*r*(a/b)*(a/b)=H*V*a/b := by
    calc
      _ = H*V*(a*a⁻¹)*(r*r⁻¹)*(b*b⁻¹)*(a/b) := by
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      _ = _ := by rw [mul_inv_cancel₀ ha,mul_inv_cancel₀ hr,mul_inv_cancel₀ hb];ring
  have hsecond : (a*U)*(J/(b*s))*s=U*J*a/b := by
    calc
      _ = U*J*(a/b)*(s*s⁻¹) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
      _ = _ := by rw [mul_inv_cancel₀ hs];ring
  calc
    _ = ((H*V-U*J)/k)*((c/b)/(c/a)) := by ring
    _ = ((H*V-U*J)/k)*(a/b) := by rw [hratio]
    _ = (H*V*a/b-U*J*a/b)/k := by ring
    _ = _ := by rw [hfirst,hsecond]

theorem low_frequency_amplitude_zero_response_scale_identity (ell : ℕ) {Z W : ℂ}
    (hZ : 0<Z.re) (hW : 0<W.re) :
    lowFrequencyAmplitudeZeroResponseGreen ell Z W*lowFrequencyAmplitudeZeroResponseM ell W/
      lowFrequencyAmplitudeZeroResponseM ell Z=
      (lowFrequencyAmplitudeZeroResponseHScale ell Z*lowFrequencyAmplitudeZeroResponseVScale ell W*
        exteriorAnalyticRho Z*(exteriorAnalyticRho Z/exteriorAnalyticRho W)^(2*ell)-
          lowFrequencyAmplitudeZeroResponseVScale ell Z*lowFrequencyAmplitudeZeroResponseHScale ell W*
            exteriorAnalyticRho W)/(-(staticInfinityNormalization ell:ℂ)) := by
  have hz := StaticHorizonComplex.rho_nonzero (Or.inl hZ)
  have hw := StaticHorizonComplex.rho_nonzero (Or.inl hW)
  have hc : lowFrequencyActualUPConstant ell≠0 := by
    simpa only [zero_mul,low_frequency_amplitude_complex_zero] using low_frequency_amplitude_zero_response_polynomial_guard ell Z
  have hK : -(staticInfinityNormalization ell:ℂ)≠0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  have hp : (exteriorAnalyticRho Z/exteriorAnalyticRho W)^(2*ell)=
      ((exteriorAnalyticRho Z)^ell/(exteriorAnalyticRho W)^ell)*
        ((exteriorAnalyticRho Z)^ell/(exteriorAnalyticRho W)^ell) := by
    rw [two_mul,pow_add]
    simp only [div_pow]
  have ha := scale_algebra ((exteriorAnalyticRho Z)^ell) ((exteriorAnalyticRho W)^ell)
    (exteriorAnalyticRho Z) (exteriorAnalyticRho W) (StaticHorizonComplex.value ell Z)
    (StaticHorizonComplex.value ell W) (StaticInfinityComplex.value ell Z) (StaticInfinityComplex.value ell W)
    (lowFrequencyActualUPConstant ell) (-(staticInfinityNormalization ell:ℂ))
    (pow_ne_zero ell hz) (pow_ne_zero ell hw) hz hw hc hK
  rw [low_frequency_amplitude_zero_response_reference_formula,low_frequency_amplitude_zero_response_reference_formula,hp]
  dsimp [lowFrequencyAmplitudeZeroResponseGreen,lowFrequencyAmplitudeZeroResponseHScale,lowFrequencyAmplitudeZeroResponseVScale]
  simpa only [pow_succ,mul_assoc] using ha

/-- Actual static propagation response grows at most linearly in the
later radial variable on an ordered physical ray. Weighted static fields
and radial comparability are outputs of frozen actual theorems. -/
theorem low_frequency_amplitude_zero_response_green_scale_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ t u : ℝ, 0≤t → t≤u →
      ‖lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ u)*
        lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)‖≤
            D*‖lowFrequencyAmplitudeZeroResponseRho A σ u‖ := by
  obtain ⟨c,C,hc,hC,hgeo⟩ := low_frequency_amplitude_zero_response_radial_bounds hA hσ
  obtain ⟨B,hB,hfields⟩ := low_frequency_amplitude_zero_response_static_field_bounds ell hell hA hσ
  let L := C/c
  have hL : 0<L := div_pos hC hc
  let K := staticInfinityNormalization ell
  have hK : 0<K := static_infinity_normalization_positive ell
  let D := B^2*(L^(2*ell+1)+1)/K
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro t u ht htu
  have hu : 0≤u := ht.trans htu
  let rt := lowFrequencyAmplitudeZeroResponseRho A σ t
  let ru := lowFrequencyAmplitudeZeroResponseRho A σ u
  have hru : 0<‖ru‖ := lt_of_lt_of_le (mul_pos hc (by linarith : 0<1+u)) (hgeo u hu).1
  have hrt : ‖rt‖≤L*‖ru‖ := by
    calc
      _ ≤ C*(1+t) := (hgeo t ht).2
      _ ≤ C*(1+u) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = L*(c*(1+u)) := by dsimp [L];field_simp [hc.ne'];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgeo u hu).1 hL.le
  have hratio : ‖rt/ru‖≤L := by rw [norm_div];exact (div_le_iff₀ hru).mpr hrt
  have hpower := pow_le_pow_left₀ (norm_nonneg (rt/ru)) hratio (2*ell)
  have hHt : ‖lowFrequencyAmplitudeZeroResponseHScale ell (exteriorRayPoint A 0 σ t)‖≤B := (hfields t ht).1
  have hHu : ‖lowFrequencyAmplitudeZeroResponseHScale ell (exteriorRayPoint A 0 σ u)‖≤B := (hfields u hu).1
  have hVt : ‖lowFrequencyAmplitudeZeroResponseVScale ell (exteriorRayPoint A 0 σ t)‖≤B := (hfields t ht).2
  have hVu : ‖lowFrequencyAmplitudeZeroResponseVScale ell (exteriorRayPoint A 0 σ u)‖≤B := (hfields u hu).2
  have hfirst : ‖lowFrequencyAmplitudeZeroResponseHScale ell (exteriorRayPoint A 0 σ t)*
      lowFrequencyAmplitudeZeroResponseVScale ell (exteriorRayPoint A 0 σ u)*rt*(rt/ru)^(2*ell)‖≤
        B^2*L^(2*ell+1)*‖ru‖ := by
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ (B*B)*(L*‖ru‖)*L^(2*ell) := mul_le_mul
        (mul_le_mul (mul_le_mul hHt hVu (norm_nonneg _) hB.le) hrt (norm_nonneg _) (by positivity))
        hpower (by positivity) (by positivity)
      _ = _ := by rw [pow_succ];ring
  have hsecond : ‖lowFrequencyAmplitudeZeroResponseVScale ell (exteriorRayPoint A 0 σ t)*
      lowFrequencyAmplitudeZeroResponseHScale ell (exteriorRayPoint A 0 σ u)*ru‖≤B^2*‖ru‖ := by
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hVt hHu (norm_nonneg _) hB.le) (norm_nonneg _)).trans_eq (by ring)
  have hzt : 0<(exteriorRayPoint A 0 σ t).re := by simpa [exterior_ray_re] using hA
  have hzu : 0<(exteriorRayPoint A 0 σ u).re := by simpa [exterior_ray_re] using hA
  rw [low_frequency_amplitude_zero_response_scale_identity ell hzt hzu,norm_div,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
  have hsum := (norm_sub_le _ _).trans (add_le_add hfirst hsecond)
  exact (div_le_div_of_nonneg_right hsum hK.le).trans_eq (by dsimp [D,K];ring)

end RWZ
