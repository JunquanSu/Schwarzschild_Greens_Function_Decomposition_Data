import RWZ.ExteriorInverseUniform

/-! Semantic controls for the actual exterior branch. These statements
reject periodic horizon-branch resets and the false right-halfplane
claim for tilted far rays. No external numerical oracle is used. -/

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

theorem exterior_complex_injective {X Y : ℂ} (hX : 0 < X.re) (hY : 0 < Y.re)
    (he : exteriorComplexRho X = exteriorComplexRho Y) : X = Y := by
  rw [←(exterior_complex_inverse X hX).2,he,(exterior_complex_inverse Y hY).2]

/-- The physical exterior inverse cannot be reset after one imaginary
period, although its exponential defining equation is periodic. -/
theorem exterior_complex_periodic_reset_rejected (X : ℂ) (hX : 0 < X.re) :
    exteriorComplexRho (X+(2*Real.pi:ℝ)*Complex.I) ≠ exteriorComplexRho X := by
  intro he
  have hY : 0 < (X+(2*Real.pi:ℝ)*Complex.I).re := by simpa using hX
  have hh := exterior_complex_injective hY hX he
  have hi := congrArg Complex.im hh
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero] at hi
  linarith [Real.pi_pos]

theorem exterior_complex_conjugate (X : ℂ) (hX : 0 < X.re) :
    exteriorComplexRho (conj X) = conj (exteriorComplexRho X) := by
  have hi := exterior_complex_inverse X hX
  apply (exterior_complex_unique (conj X) (conj (exteriorComplexRho X))
    (by simpa using hX) (exterior_conj_slit hi.1) ?_).symm
  rw [exterior_tortoise_conj hi.1,hi.2]

/-- A nonzero left tilt really crosses Re X=0. The far-sector inverse,
not a claim that this ray stays in the right halfplane, is required. -/
theorem exterior_tilt_negative_real (h η σ : ℝ) (hη : 0 < η) :
    (exteriorRayPoint h (-η) σ ((h+1)/η)).re = -1 := by
  rw [exterior_ray_re]
  field_simp [ne_of_gt hη]
  ring

/-- Actual physical potential tail on the GLUED branch. -/
theorem exterior_physical_tail (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ∈ exteriorFarDomain,
      ‖exteriorPotential p ell X‖ ≤ C/‖X‖^2 := by
  obtain ⟨C,hC,hb⟩ := exterior_far_physical_tail p ell hell
  exact ⟨C,hC,fun X hX => by rw [exterior_potential_far p ell X hX]; exact hb X hX⟩

/-- The far tilted-ray integral is also for the SAME glued physical
potential used in the whole-halfplane C/h theorem. The parameter is dt;
on vertical rays it is exactly spatial arclength. -/
theorem exterior_physical_far_ray_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ B C : ℝ, 8 < B ∧ 0 < C ∧ ∀ h η σ : ℝ, |h| ≤ 1 → |η| ≤ 1/4 →
      (σ = 1 ∨ σ = -1) →
        IntegrableOn (fun t => ‖exteriorPotential p ell (exteriorRayPoint h η σ t)‖) (Ioi B) ∧
        (∫ t in Ioi B, ‖exteriorPotential p ell (exteriorRayPoint h η σ t)‖) ≤ C/B := by
  obtain ⟨B,hB,hdom⟩ := exterior_ray_far_domain
  obtain ⟨C,hC,hfar⟩ := exterior_physical_tail p ell hell
  refine ⟨B,C,hB,hC,?_⟩
  intro h η σ hh hη hσ
  have hB0 : 0 < B := by linarith
  have hmap (t : ℝ) (ht : t ∈ Ioi B) := hdom h η σ t hh hη hσ ht
  have hc : ContinuousOn (fun t => ‖exteriorPotential p ell (exteriorRayPoint h η σ t)‖) (Ioi B) :=
    (((exterior_potential_analytic p ell hell).continuousOn).comp
      (by unfold exteriorRayPoint; fun_prop) (fun t ht => Or.inr (hmap t ht))).norm
  apply exterior_tail_integral_majorized hB0 hc (fun _ _ => norm_nonneg _)
  intro t ht
  have ht0 : 0 < t := hB0.trans ht
  have hn : t ≤ ‖exteriorRayPoint h η σ t‖ := by
    have hb := Complex.abs_im_le_norm (exteriorRayPoint h η σ t)
    rwa [exterior_ray_abs_im h η hσ ht0.le] at hb
  exact (hfar _ (hmap t ht)).trans
    (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos ht0) (pow_le_pow_left₀ ht0.le hn 2))

end RWZ
