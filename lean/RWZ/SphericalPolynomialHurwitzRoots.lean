import RWZ.SphericalPolynomialHurwitzEnergy
import RWZ.SphericalPolynomialHurwitzInfinity
import RWZ.LowFrequencyAmplitudeImaginary

namespace RWZ.SphericalPolynomialHurwitz
open Set Filter Complex Polynomial
open scoped Topology

/-- The actual finite spherical polynomial cannot vanish at any open-RHP
frequency. Every generic energy premise is discharged with its actual
free centrifugal state; no root or solution-bound premise is supplied. -/
theorem polynomial_open_right_half_plane_ne_zero (ell : ℕ) {s : ℂ} (hs : 0<s.re) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval s≠0 := by
  intro hp
  have hs0 : s≠0 := by intro h; simp [h] at hs
  let V : ℝ → ℝ := fun r => (ell:ℝ)*((ell:ℝ)+1)/r^2
  have hV (r : ℝ) (_hr : r∈Ici (1:ℝ)) : 0≤V r := by dsimp [V]; positivity
  have hv (r : ℝ) (hr : r∈Ici (1:ℝ)) :=
    free_value_hasDerivAt ell s (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))
  have hj (r : ℝ) (hr : r∈Ici (1:ℝ)) :
      HasDerivAt (freeFirst ell s) ((s^2+(V r:ℂ))*freeValue ell s r) r := by
    convert free_first_hasDerivAt ell s (ne_of_gt (lt_of_lt_of_le zero_lt_one hr)) using 1
    simp [V]
  have hzero : freeValue ell s 1=0 := by
    simp [freeValue,lowFrequencyAmplitudeEnvelope,hp]
  have ht := free_state_decay ell hs
  have hz := half_line_dirichlet_zero hs hV hv hj hzero ht.1 ht.2
  have he : (fun r : ℝ => lowFrequencyAmplitudeEnvelope ell s (r:ℂ)) =ᶠ[atTop]
      (fun _ => (0:ℂ)) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have h := hz r hr
    dsimp [freeValue] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  have hlim : Tendsto (fun r : ℝ => lowFrequencyAmplitudeEnvelope ell s (r:ℂ))
      atTop (𝓝 0) := tendsto_const_nhds.congr' he.symm
  exact pow_ne_zero ell hs0 (tendsto_nhds_unique (free_envelope_unit ell s) hlim)

/-- Actual free spherical polynomial has no zero on the entire CLOSED RHP. -/
theorem polynomial_closed_right_half_plane_ne_zero (ell : ℕ) {s : ℂ} (hs : 0≤s.re) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval s≠0 := by
  rcases eq_or_lt_of_le hs with he|hp
  · have hrepr : s=(s.im:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [←he]
    rw [hrepr]
    exact low_frequency_amplitude_imaginary_ne_zero ell s.im
  · exact polynomial_open_right_half_plane_ne_zero ell hp

/-- Every actual spherical-polynomial root lies strictly in the left half-plane. -/
theorem polynomial_root_re_neg (ell : ℕ) {s : ℂ}
    (hs : (lowFrequencyAmplitudeComplexPolynomial ell).eval s=0) : s.re<0 := by
  by_contra h
  exact polynomial_closed_right_half_plane_ne_zero ell (le_of_not_gt h) hs

theorem polynomial_roots_re_neg (ell : ℕ) {s : ℂ}
    (hs : s∈(lowFrequencyAmplitudeComplexPolynomial ell).roots) : s.re<0 :=
  polynomial_root_re_neg ell (Polynomial.isRoot_of_mem_roots hs)

end RWZ.SphericalPolynomialHurwitz
