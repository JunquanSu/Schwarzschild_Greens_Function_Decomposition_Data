import RWZ.SphericalRHPSeparationFactor
import RWZ.SphericalPolynomialHurwitz

namespace RWZ.SphericalRHPSeparation
open Complex Polynomial

private theorem norm_product_differences (rs : Multiset ℂ) (z : ℂ) :
    ‖(rs.map (fun r => z-r)).prod‖=(rs.map (fun r => ‖z-r‖)).prod := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons r rs ih =>
    simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul] using
      congrArg (fun t => ‖z-r‖*t) ih

/-- Generic finite factorization instrument; root sign is an explicit premise. -/
theorem monic_polynomial_lower (P : ℂ[X]) (hp : P.Monic)
    (hr : ∀ r∈P.roots,r.re<0) :
    ∃ c : ℝ,0<c ∧ ∀ z : ℂ,0≤z.re →
      c*(1+‖z‖)^P.natDegree≤‖P.eval z‖ := by
  classical
  obtain ⟨c,hc,he⟩ := root_multiset_lower P.roots hr
  have hcard : P.roots.card=P.natDegree :=
    by simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
  refine ⟨c,hc,?_⟩
  intro z hz
  have hprod : P.eval z=(P.roots.map (fun r => z-r)).prod := by
    conv_lhs => rw [←Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard]
    simp only [Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [hprod,norm_product_differences]
  simpa only [hcard] using he z hz

/-- Frequency-uniform actual spherical polynomial lower bound on the
entire closed RHP. Root signs and degree are discharged with actual data. -/
theorem actual_polynomial_lower (ell : ℕ) :
    ∃ c : ℝ,0<c ∧ ∀ z : ℂ,0≤z.re →
      c*(1+‖z‖)^ell≤‖(lowFrequencyAmplitudeComplexPolynomial ell).eval z‖ := by
  have hp : (lowFrequencyAmplitudeComplexPolynomial ell).Monic :=
    (low_frequency_amplitude_polynomial_monic ell).map _
  have hd : (lowFrequencyAmplitudeComplexPolynomial ell).natDegree=ell := by
    simpa [lowFrequencyAmplitudeComplexPolynomial] using low_frequency_amplitude_polynomial_degree ell
  obtain ⟨c,hc,he⟩ := monic_polynomial_lower (lowFrequencyAmplitudeComplexPolynomial ell) hp
    (fun r hr => SphericalPolynomialHurwitz.polynomial_roots_re_neg ell hr)
  refine ⟨c,hc,?_⟩
  simpa only [hd] using he

end RWZ.SphericalRHPSeparation
