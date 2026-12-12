import RWZ.ExteriorCollarCalculus

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

theorem spatial_jost_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X s : ℂ} {eta sig : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    HasDerivAt (spatialJost p ell eta sig s)
      ((-Complex.exp (-s*X)/speed eta sig)*
        ExteriorJost.wavePrime (spatialPotential p ell X eta sig) (damping s eta sig) 0) X := by
  have hi := spatial_potential_integrable p ell hell hX heta hsig
  have hc := spatial_potential_continuous p ell hell hX heta hsig
  have hder := ((ExteriorJost.in_derivative hd (damping_ne_zero hs hsig) hi hc (-(0:ℝ))).scomp
    0 (hasDerivAt_id 0).neg).const_mul (Complex.exp (-s*X))
  have he := complex_derivative_from_forward (speed_ne_zero eta hsig) (le_refl 0)
    (by simpa using (spatial_jost_holomorphic p ell hell heta hsig hs hd X hX).differentiableAt)
    (fun t ht => spatial_jost_forward p ell X s eta sig ht) hder
  convert he using 1 <;> simp only [neg_zero,neg_smul,one_smul,Complex.ofReal_zero,mul_zero,add_zero]
  ring

/-- Actual physical complex ODE on the high right spatial overlap.
The far continuation beyond Re X=0 remains on the glued far sheet. -/
theorem spatial_jost_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X s : ℂ} {eta sig : ℝ} (hX : X ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    HasDerivAt (deriv (spatialJost p ell eta sig s))
      ((s^2+exteriorPotential p ell X)*spatialJost p ell eta sig s X) X := by
  have hi := spatial_potential_integrable p ell hell hX heta hsig
  have hc := spatial_potential_continuous p ell hell hX heta hsig
  have hg (t : ℝ) := ((ExteriorJost.in_derivative hd (damping_ne_zero hs hsig) hi hc (-t)).scomp
    t (hasDerivAt_id t).neg).const_mul (Complex.exp (-s*X))
  have hp := ((ExteriorJost.wave_prime_derivative hd (damping_ne_zero hs hsig) hi hc (-(0:ℝ))).scomp
    0 (hasDerivAt_id 0).neg).const_mul (-Complex.exp (-s*X))
  have hgp (t : ℝ) : HasDerivAt
      (fun u : ℝ => Complex.exp (-s*X)*ExteriorJost.wave (spatialPotential p ell X eta sig) (damping s eta sig) (-u))
      (-Complex.exp (-s*X)*ExteriorJost.wavePrime (spatialPotential p ell X eta sig) (damping s eta sig) (-t)) t := by
    convert hg t using 1
    simp only [neg_smul,one_smul]
    ring
  have he := complex_second_from_forward (spatial_domain_open sig)
    (spatial_jost_holomorphic p ell hell heta hsig hs hd) hX (speed_ne_zero eta hsig)
    (fun t ht => spatial_jost_forward p ell X s eta sig ht) hgp hp
  convert he using 1
  simp only [neg_zero,neg_smul,one_smul,spatialPotential,forwardPoint,abs_zero,
    Complex.ofReal_zero,mul_zero,add_zero,spatialJost,ExteriorJost.wave,Complex.exp_zero,one_mul]
  field_simp [speed_ne_zero eta hsig]
  unfold damping
  ring

theorem far_spatial_prime (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (hX : base h B sig ∈ spatialDomain sig)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    deriv (spatialJost p ell eta sig s) (base h B sig) = farPrime p ell h B eta sig s 0 := by
  simpa only [farPrime,spatial_potential_at_base,neg_zero] using
    (spatial_jost_derivative p ell hell hX heta hsig hs hd).deriv

end RWZ.ExteriorCollar
