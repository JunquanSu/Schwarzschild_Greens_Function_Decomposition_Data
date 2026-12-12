import RWZ.LowFrequencyAmplitudeAngularResidual
import RWZ.SphericalSheetComparisonRatio

namespace RWZ
open Set Filter Complex Polynomial Finset ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_angular_actual_reference_norms (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ c S : ℝ, 0<κ ∧ 0<c ∧ 0<S ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ Z : ℂ, Z.re=A →
        c*Real.exp (-s*Z).re*(‖s‖+1/‖exteriorAnalyticRho Z‖)^ell ≤
          ‖lowFrequencyAmplitudeSheetReference ell s Z‖ ∧
        ‖lowFrequencyAmplitudeSheetReference ell s Z‖ ≤
          S*Real.exp (-s*Z).re*(‖s‖+1/‖exteriorAnalyticRho Z‖)^ell := by
  classical
  let P := lowFrequencyAmplitudeComplexPolynomial ell
  let S : ℝ := ∑ j ∈ range (ell+1),‖P.coeff j‖
  have hS : 0≤S := Finset.sum_nonneg (fun j hj => norm_nonneg _)
  have hdeg : P.natDegree ≤ ell := by
    simp only [P,lowFrequencyAmplitudeComplexPolynomial,Polynomial.natDegree_map,
      low_frequency_amplitude_polynomial_degree,le_refl]
  obtain ⟨κ,c,hκ,hc,he⟩ := low_frequency_amplitude_angular_actual_polynomial_lower ell A
  refine ⟨κ,c,S+1,hκ,hc,by linarith,?_⟩
  filter_upwards [he] with ν hν s hs him Z hZA
  have hZ : Z ∈ exteriorAnalyticDomain := Or.inl (by change 0<Z.re; rw [hZA]; exact hA)
  let q := ‖exteriorAnalyticRho Z‖
  have hq : 0<q := norm_pos_iff.mpr (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1)
  have hl := hν s hs him Z hZ hZA
  have hu := spherical_sheet_polynomial_upper P ell hdeg (s*exteriorAnalyticRho Z)
  have hn : ‖s*exteriorAnalyticRho Z‖=‖s‖*q := norm_mul _ _
  rw [hn] at hl hu
  have hp : (‖s‖+1/q)^ell=(1+‖s‖*q)^ell/q^ell := by
    rw [←div_pow]
    congr 1
    field_simp [hq.ne']
    ring
  have hu' : ‖P.eval (s*exteriorAnalyticRho Z)‖ ≤ (S+1)*(1+‖s‖*q)^ell :=
    hu.trans (by nlinarith [pow_nonneg (show 0≤1+‖s‖*q by positivity) ell])
  have href : ‖lowFrequencyAmplitudeSheetReference ell s Z‖=
      Real.exp (-s*Z).re*‖P.eval (s*exteriorAnalyticRho Z)‖/q^ell := by
    simp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,P,q,norm_mul,norm_div,norm_pow,Complex.norm_exp,mul_div_assoc]
  rw [href,hp]
  constructor
  · have hh := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hl (pow_pos hq ell).le) (Real.exp_pos (-s*Z).re).le
    convert hh using 1 <;> ring
  · have hh := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hu' (pow_pos hq ell).le) (Real.exp_pos (-s*Z).re).le
    convert hh using 1 <;> ring

theorem low_frequency_amplitude_angular_actual_reference_ratio (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ B : ℝ, 0<κ ∧ 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        0 ≤ (damping s σ).re → ∀ t u : ℝ, 0≤t → t≤u →
          ‖lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
            lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t)‖ ≤ B := by
  obtain ⟨κ,c,S,hκ,hc,hS,he⟩ := low_frequency_amplitude_angular_actual_reference_norms ell A hA
  obtain ⟨D,hD,horder⟩ := SphericalSheetComparison.actual_radial_order A hA
  have hD0 : 0<D := by linarith
  let B := (S/c)*D^ell
  refine ⟨κ,B,hκ,mul_pos (div_pos hS hc) (pow_pos hD0 _),?_⟩
  filter_upwards [he] with ν hν s hs him σ hσ hd t u ht htu
  let Z := exteriorRayPoint A 0 σ t
  let W := exteriorRayPoint A 0 σ u
  have hZA : Z.re=A := by simp [Z,exterior_ray_re]
  have hWA : W.re=A := by simp [W,exterior_ray_re]
  have hZ : Z ∈ exteriorAnalyticDomain := Or.inl (by change 0<Z.re; rw [hZA]; exact hA)
  have hW : W ∈ exteriorAnalyticDomain := Or.inl (by change 0<W.re; rw [hWA]; exact hA)
  let x := ‖exteriorAnalyticRho Z‖
  let y := ‖exteriorAnalyticRho W‖
  have hx : 0<x := norm_pos_iff.mpr (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1)
  have hy : 0<y := norm_pos_iff.mpr (exterior_slit_rho_ne_zero (exterior_analytic_inverse W hW).1)
  have horder' : x ≤ D*y := horder Z W hZA hWA (by
    rcases hσ with rfl|rfl <;> simpa [Z,W,exteriorRayPoint,abs_of_nonneg ht,abs_of_nonneg (ht.trans htu)] using htu)
  have hinv : 1/y ≤ D/x := (div_le_div_iff₀ hy hx).mpr (by simpa using horder')
  have hbase : ‖s‖+1/y ≤ D*(‖s‖+1/x) := by
    have hn := mul_le_mul_of_nonneg_right hD (norm_nonneg s)
    calc
      _ ≤ D*‖s‖+D/x := add_le_add (by simpa only [one_mul] using hn) hinv
      _ = _ := by ring
  have hp := pow_le_pow_left₀ (show 0≤‖s‖+1/y by positivity) hbase ell
  have hphase : Real.exp (-s*W).re ≤ Real.exp (-s*Z).re := by
    apply Real.exp_le_exp.mpr
    simp only [damping,speed,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add,mul_one] at hd
    dsimp [Z,W,exteriorRayPoint]
    simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,zero_add,add_zero,mul_one]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr htu)]
  have hl := (hν s hs him Z hZA).1
  have hu := (hν s hs him W hWA).2
  have hn : 0<‖lowFrequencyAmplitudeSheetReference ell s Z‖ :=
    (mul_pos (mul_pos hc (Real.exp_pos _)) (pow_pos (by positivity : 0<‖s‖+1/x) ell)).trans_le hl
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ S*Real.exp (-s*W).re*(‖s‖+1/y)^ell := hu
    _ ≤ S*Real.exp (-s*Z).re*(D*(‖s‖+1/x))^ell :=
      mul_le_mul (mul_le_mul_of_nonneg_left hphase hS.le) hp (by positivity) (by positivity)
    _ = B*(c*Real.exp (-s*Z).re*(‖s‖+1/x)^ell) := by
      dsimp [B]
      rw [mul_pow]
      field_simp [hc.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by dsimp [B]; positivity)

end RWZ
