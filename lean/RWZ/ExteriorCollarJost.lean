import RWZ.ExteriorCollarPotential

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def base (h B sig : ℝ) : ℂ := (h:ℂ)+(sig*B:ℝ)*Complex.I
noncomputable def damping (s : ℂ) (eta sig : ℝ) : ℂ := s*speed eta sig
noncomputable def farEnvelope (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  ExteriorJost.envelope (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)
noncomputable def farFlux (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  ExteriorJost.flux (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)
noncomputable def farJost (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-s*base h B sig)*ExteriorJost.wave (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)
noncomputable def farPrime (p : Parity) (ell : ℕ) (h B eta sig : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (-Complex.exp (-s*base h B sig)/speed eta sig)*
    ExteriorJost.wavePrime (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)

theorem damping_ne_zero {s : ℂ} {eta sig : ℝ} (hs : s ≠ 0) (hsig : sig = 1 ∨ sig = -1) :
    damping s eta sig ≠ 0 := mul_ne_zero hs (speed_ne_zero eta hsig)

theorem damping_norm_lower {s : ℂ} {eta sig : ℝ} (hsig : sig = 1 ∨ sig = -1) :
    ‖s‖ ≤ ‖damping s eta sig‖ := by
  rw [damping,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (speed_norm_lower eta hsig)

theorem point_eq_base (h B eta sig t : ℝ) : point h B eta sig t = base h B sig+speed eta sig*(t:ℂ) := rfl

theorem phase_identity (h B eta sig t : ℝ) (s : ℂ) :
    Complex.exp (-s*base h B sig)*Complex.exp (damping s eta sig*((-t:ℝ):ℂ)) =
      Complex.exp (-s*point h B eta sig t) := by
  rw [←Complex.exp_add]
  congr 1
  unfold point base damping
  push_cast
  ring

theorem far_value_formula (p : Parity) (ell : ℕ) (h B eta sig t : ℝ) (s : ℂ) :
    farJost p ell h B eta sig s t =
      Complex.exp (-s*point h B eta sig t)*farEnvelope p ell h B eta sig s t := by
  unfold farJost ExteriorJost.wave farEnvelope
  rw [←mul_assoc,phase_identity]

theorem far_prime_formula (p : Parity) (ell : ℕ) (h B eta sig t : ℝ) (s : ℂ)
    (hs : s ≠ 0) (hsig : sig = 1 ∨ sig = -1) :
    farPrime p ell h B eta sig s t = -s*Complex.exp (-s*point h B eta sig t)*
      (farEnvelope p ell h B eta sig s t+farFlux p ell h B eta sig s t/damping s eta sig) := by
  have hv := speed_ne_zero eta hsig
  have hz := damping_ne_zero (eta := eta) hs hsig
  unfold farPrime ExteriorJost.wavePrime farEnvelope farFlux
  rw [show (-Complex.exp (-s*base h B sig)/speed eta sig)*
      (Complex.exp (damping s eta sig*((-t:ℝ):ℂ))*(damping s eta sig*
        ExteriorJost.envelope (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)+
        ExteriorJost.flux (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t))) =
      -(Complex.exp (-s*base h B sig)*Complex.exp (damping s eta sig*((-t:ℝ):ℂ)))/speed eta sig*
        (damping s eta sig*ExteriorJost.envelope (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)+
        ExteriorJost.flux (mirrorPotential p ell h B eta sig) (damping s eta sig) (-t)) by ring,phase_identity]
  field_simp [hz,hv]
  unfold damping
  ring

/-- Both actual spatial rows have the outgoing unit limit, even at
nonzero zero-damping parameters. The ray lies on the proved far sheet. -/
theorem far_unit_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (ha : RayAdmissible h B eta sig) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) :
    Tendsto (fun t => farJost p ell h B eta sig s t/Complex.exp (-s*point h B eta sig t)) atTop (𝓝 1) ∧
    Tendsto (fun t => farPrime p ell h B eta sig s t/(-s*Complex.exp (-s*point h B eta sig t))) atTop (𝓝 1) := by
  have hz := damping_ne_zero (eta := eta) hs ha.2.2.2
  have hi := mirror_potential_integrable p ell hell ha
  have hc := mirror_potential_continuous p ell hell ha
  have he := (ExteriorJost.envelope_atBot hd hz hi hc).comp tendsto_neg_atTop_atBot
  have hf := (ExteriorJost.flux_atBot hd hz hi hc).comp tendsto_neg_atTop_atBot
  constructor
  · apply he.congr'
    filter_upwards [] with t
    rw [far_value_formula]
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    rfl
  · have ht := he.add (hf.div_const (damping s eta sig))
    simp only [zero_div,add_zero] at ht
    apply ht.congr'
    filter_upwards [] with t
    rw [far_prime_formula p ell h B eta sig t s hs ha.2.2.2]
    simp only [mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]
    rfl

theorem far_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (ha : RayAdmissible h B eta sig) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) (t : ℝ) :
    HasDerivAt (farJost p ell h B eta sig s) (speed eta sig*farPrime p ell h B eta sig s t) t := by
  have hi := mirror_potential_integrable p ell hell ha
  have hc := mirror_potential_continuous p ell hell ha
  have he := ((ExteriorJost.in_derivative hd (damping_ne_zero hs ha.2.2.2) hi hc (-t)).scomp
    t (hasDerivAt_id t).neg).const_mul (Complex.exp (-s*base h B sig))
  convert he using 1
  unfold farPrime
  field_simp [speed_ne_zero eta ha.2.2.2]
  ring

theorem far_prime_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig t : ℝ} {s : ℂ} (ha : RayAdmissible h B eta sig) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s eta sig).re) (ht : 0 ≤ t) :
    HasDerivAt (farPrime p ell h B eta sig s)
      (speed eta sig*(s^2+exteriorPotential p ell (point h B eta sig t))*farJost p ell h B eta sig s t) t := by
  have hi := mirror_potential_integrable p ell hell ha
  have hc := mirror_potential_continuous p ell hell ha
  have he := ((ExteriorJost.wave_prime_derivative hd (damping_ne_zero hs ha.2.2.2) hi hc (-t)).scomp
    t (hasDerivAt_id t).neg).const_mul (-Complex.exp (-s*base h B sig)/speed eta sig)
  convert he using 1
  simp only [farJost,mirrorPotential,mirrorQ,abs_neg,abs_of_nonneg ht,neg_smul,one_smul]
  field_simp [speed_ne_zero eta ha.2.2.2]
  simp only [damping,mul_pow,neg_mul]
  ring

end RWZ.ExteriorCollar
