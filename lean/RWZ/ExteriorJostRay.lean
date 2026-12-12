import RWZ.ExteriorJostCAS

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def speed (σ : ℝ) : ℂ := (σ:ℂ)*Complex.I
noncomputable def damping (s : ℂ) (σ : ℝ) : ℂ := s*speed σ
noncomputable def rayEnvelope (p : Parity) (ell : ℕ) (h σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  envelope (rayPotential p ell h σ) (damping s σ) (-t)
noncomputable def rayFlux (p : Parity) (ell : ℕ) (h σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  flux (rayPotential p ell h σ) (damping s σ) (-t)
noncomputable def outgoingJost (p : Parity) (ell : ℕ) (h σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-s*(h:ℂ))*wave (rayPotential p ell h σ) (damping s σ) (-t)
/-- Spatial derivative, rather than derivative with respect to t. -/
noncomputable def outgoingPrime (p : Parity) (ell : ℕ) (h σ : ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (-Complex.exp (-s*(h:ℂ))/speed σ)*wavePrime (rayPotential p ell h σ) (damping s σ) (-t)

theorem speed_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : (speed σ)^2 = -1 :=
  vertical_speed_square hσ
theorem speed_norm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖speed σ‖ = 1 := by
  rcases hσ with rfl|rfl <;> norm_num [speed]
theorem speed_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : speed σ ≠ 0 := by
  exact norm_pos_iff.mp (by rw [speed_norm hσ]; norm_num)
theorem damping_norm (s : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖damping s σ‖ = ‖s‖ := by
  rw [damping,norm_mul,speed_norm hσ,mul_one]
theorem damping_ne_zero {s : ℂ} {σ : ℝ} (hs : s ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    damping s σ ≠ 0 := mul_ne_zero hs (speed_ne_zero hσ)

theorem phase_identity (h σ t : ℝ) (s : ℂ) :
    Complex.exp (-s*(h:ℂ))*Complex.exp (damping s σ*((-t:ℝ):ℂ)) =
      Complex.exp (-s*exteriorRayPoint h 0 σ t) := by
  rw [←Complex.exp_add]
  congr 1
  unfold exteriorRayPoint damping speed
  push_cast
  ring

theorem outgoing_value_formula (p : Parity) (ell : ℕ) (h σ t : ℝ) (s : ℂ) :
    outgoingJost p ell h σ s t =
      Complex.exp (-s*exteriorRayPoint h 0 σ t)*rayEnvelope p ell h σ s t := by
  unfold outgoingJost wave rayEnvelope
  rw [←mul_assoc,phase_identity]

theorem outgoing_prime_formula (p : Parity) (ell : ℕ) (h σ t : ℝ) (s : ℂ)
    (hs : s ≠ 0) (hσ : σ = 1 ∨ σ = -1) :
    outgoingPrime p ell h σ s t =
      -s*Complex.exp (-s*exteriorRayPoint h 0 σ t)*
        (rayEnvelope p ell h σ s t+rayFlux p ell h σ s t/damping s σ) := by
  have hv := speed_ne_zero hσ
  have hz := damping_ne_zero hs hσ
  unfold outgoingPrime wavePrime rayEnvelope rayFlux
  rw [show (-Complex.exp (-s*(h:ℂ))/speed σ)*
      (Complex.exp (damping s σ*((-t:ℝ):ℂ))*(damping s σ*
        envelope (rayPotential p ell h σ) (damping s σ) (-t)+
        flux (rayPotential p ell h σ) (damping s σ) (-t))) =
      -(Complex.exp (-s*(h:ℂ))*Complex.exp (damping s σ*((-t:ℝ):ℂ)))/speed σ*
        (damping s σ*envelope (rayPotential p ell h σ) (damping s σ) (-t)+
        flux (rayPotential p ell h σ) (damping s σ) (-t)) by ring,phase_identity]
  field_simp [hz,hv]
  unfold damping
  ring

theorem outgoing_unit_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun t => outgoingJost p ell h σ s t/
      Complex.exp (-s*exteriorRayPoint h 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t => outgoingPrime p ell h σ s t/
      (-s*Complex.exp (-s*exteriorRayPoint h 0 σ t))) atTop (𝓝 1) := by
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have he := (envelope_atBot hd hz hi hc).comp tendsto_neg_atTop_atBot
  have hf := (flux_atBot hd hz hi hc).comp tendsto_neg_atTop_atBot
  constructor
  · apply he.congr'
    filter_upwards [] with t
    rw [outgoing_value_formula]
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    rfl
  · have hh := he.add (hf.div_const (damping s σ))
    simp only [zero_div,add_zero] at hh
    apply hh.congr'
    filter_upwards [] with t
    rw [outgoing_prime_formula p ell h σ t s hs hσ]
    simp only [mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]
    rfl

theorem outgoing_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    HasDerivAt (outgoingJost p ell h σ s) (speed σ*outgoingPrime p ell h σ s t) t := by
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have he := ((in_derivative hd hz hi hc (-t)).scomp t (hasDerivAt_id t).neg).const_mul
    (Complex.exp (-s*(h:ℂ)))
  convert he using 1
  unfold outgoingPrime
  field_simp [speed_ne_zero hσ]
  ring

end RWZ.ExteriorJost
