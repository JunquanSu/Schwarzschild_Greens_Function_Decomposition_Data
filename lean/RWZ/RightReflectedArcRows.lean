import RWZ.RightDirectArcFront
import RWZ.ExteriorJostUniform
import RWZ.ComplexHorizonStateAnalytic
import RWZ.GreenKernelClosedContinuationCanonical

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology
open ExteriorJost

noncomputable def rightReflectedArcH0 (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (a : ℝ) : ℂ :=
  RightJost.horizonValue p ell hell s a/Complex.exp (s*(a:ℂ))
noncomputable def rightReflectedArcH1 (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (a : ℝ) : ℂ :=
  deriv (RightJost.horizonValue p ell hell s) a/(s*Complex.exp (s*(a:ℂ)))
noncomputable def rightReflectedArcV1 (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (a : ℝ) : ℂ :=
  rightDirectArcEnvelope p ell σ s a+flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ

theorem right_reflected_arc_first_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (s : ℂ) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    RightJost.first p ell σ s a = -s*Complex.exp (-s*(a:ℂ))*rightReflectedArcV1 p ell σ s a := by
  have he := (spatial_jost_derivative_ray p ell hell ha hσ hs hd 0).deriv
  have hx : exteriorRayPoint a 0 σ 0 = (a:ℂ) := by simp [exteriorRayPoint]
  rw [hx,outgoing_prime_formula p ell a σ 0 s hs hσ,hx] at he
  simpa only [RightJost.first,rightReflectedArcV1,rightDirectArcEnvelope,rayEnvelope,rayFlux,neg_zero] using he

/-- Actual UHP canonical H has both finite-anchor unit errors from global
real potential mass. There is no desired boundary/normalization premise. -/
theorem right_reflected_arc_horizon_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : 0 ≤ s.re) (hlarge : 2*potentialMass (physicalPotential p ell) ≤ ‖s‖) (a : ℝ) :
    ‖rightReflectedArcH0 p ell hell s a-1‖ ≤ 2*potentialMass (physicalPotential p ell)/‖s‖ ∧
    ‖rightReflectedArcH1 p ell hell s a-1‖ ≤ 4*potentialMass (physicalPotential p ell)/‖s‖ := by
  let V := physicalPotential p ell
  let Q := potentialMass V
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  have hR : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hsmall : Q < ‖s‖ := by dsimp [Q,V] at *; linarith
  have hVi := (physical_potential_properties p ell hell).2.1
  have hVc := (physical_potential_properties p ell hell).1
  have hid : ((1-Q/‖s‖)⁻¹/‖s‖)*Q = Q/(‖s‖-Q) := by
    field_simp [hR.ne',(sub_pos.mpr hsmall).ne'] <;> ring
  have hcost : ((1-Q/‖s‖)⁻¹/‖s‖)*Q ≤ 2*Q/‖s‖ := by
    rw [hid]
    apply (div_le_div_iff₀ (sub_pos.mpr hsmall) hR).mpr
    have hl : 2*Q ≤ ‖s‖ := hlarge
    nlinarith
  have hcanon : RightJost.horizonValue p ell hell s = complexHorizonIN V s := by
    simpa only [RightJost.horizonValue,V,horizon_state_bounds_expansion_potential] using
      GreenKernel.ClosedContinuation.canonical_closed_eq (horizonArcExpansion p ell hell)
        (horizon_state_bounds_expansion_integrable p ell hell) s hs hs0
  constructor
  · unfold rightReflectedArcH0
    rw [hcanon,complexHorizonIN,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact (complex_horizon_envelope_error hs hs0 hVi hsmall a).trans hcost
  · unfold rightReflectedArcH1
    rw [hcanon]
    apply (complex_horizon_in_derivative_error hs hs0 hVi hsmall hVc a).trans
    have h2 := mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ)≤2)
    convert h2 using 1 <;> dsimp only [Q,V] <;> ring

/-- The genuine vertical value AND derivative rows have uniform errors on
the shifted circles for both banks. The fixed anchor need only be positive. -/
theorem right_reflected_arc_vertical_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (a : ℝ) (ha : 0 < a) :
    ∃ B K : ℝ, 0 < B ∧ 0 ≤ K ∧ ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ (damping s σ).re →
        ‖rightDirectArcEnvelope p ell σ s a‖ ≤ B ∧
        ‖rightDirectArcEnvelope p ell σ s a-1‖ ≤ K/goodRadius j ∧
        ‖rightReflectedArcV1 p ell σ s a-1‖ ≤ 2*K/goodRadius j ∧
        (1 ≤ goodRadius j → ‖rightReflectedArcV1 p ell σ s a‖ ≤ B+K) := by
  let M := rightDirectArcMass p ell a
  let B := Real.exp (8*M)
  have hM : 0 ≤ M := right_direct_arc_mass_nonnegative p ell a
  obtain ⟨D,L,hD,hL,hval⟩ := right_direct_arc_envelope_bound p ell hell a ha
  -- Use the proved value constants, while adding an explicit flux constant.
  let K := L+B*M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨max D B,K,lt_max_of_lt_left hD,hK,?_⟩
  intro j s hs σ hσ hd
  have hf := hval j s hs σ hσ hd
  have hs0 : s ≠ 0 := by intro he; rw [he,norm_zero] at hs; linarith [good_radius_positive j]
  have hi := ray_potential_integrable p ell hell ha hσ
  have hc := ray_potential_continuous p ell hell ha σ
  have hm : mass (rayPotential p ell a σ) ≤ M := right_direct_arc_mass_bound p ell a hσ
  have hR : 0 < goodRadius j := good_radius_positive j
  have hInv : (1:ℝ)/goodRadius j ≤ 8 := (div_le_iff₀ hR).mpr (by unfold goodRadius; nlinarith [Nat.cast_nonneg (α := ℝ) j])
  have he : Real.exp (mass (rayPotential p ell a σ)/‖damping s σ‖) ≤ B := by
    apply Real.exp_le_exp.mpr
    rw [damping_norm s hσ,hs]
    calc
      _ ≤ M/goodRadius j := div_le_div_of_nonneg_right hm hR.le
      _ = M*(1/goodRadius j) := by ring
      _ ≤ M*8 := mul_le_mul_of_nonneg_left hInv hM
      _ = _ := by ring
  have hflux : ‖flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ‖ ≤ (B*M)/goodRadius j := by
    rw [norm_div,damping_norm s hσ,hs]
    apply div_le_div_of_nonneg_right _ hR.le
    exact (flux_bound hd (damping_ne_zero hs0 hσ) hi hc 0).trans
      (mul_le_mul he ((partial_le hi 0).trans hm) (partial_nonneg _ _) (Real.exp_pos _).le)
  have hL' : L ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hM)
  have hBM : B*M ≤ K := by dsimp [K]; linarith
  have herr : ‖rightReflectedArcV1 p ell σ s a-1‖ ≤ 2*K/goodRadius j := by
    unfold rightReflectedArcV1
    rw [show rightDirectArcEnvelope p ell σ s a+
      flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ-1 =
      (rightDirectArcEnvelope p ell σ s a-1)+flux (rayPotential p ell a σ) (damping s σ) 0/damping s σ by ring]
    exact (norm_add_le _ _).trans (by
      have h1 := div_le_div_of_nonneg_right hL' hR.le
      have h2 := div_le_div_of_nonneg_right hBM hR.le
      calc
        _ ≤ L/goodRadius j+(B*M)/goodRadius j := add_le_add hf.2 hflux
        _ ≤ K/goodRadius j+K/goodRadius j := add_le_add h1 h2
        _ = _ := by ring)
  refine ⟨hf.1.trans (le_max_left _ _),hf.2.trans (div_le_div_of_nonneg_right hL' hR.le),herr,?_⟩
  intro hR1
  unfold rightReflectedArcV1
  apply (norm_add_le _ _).trans
  have hf' := hf.1.trans (le_max_left D B)
  have hdiv : (B*M)/goodRadius j ≤ K := by
    apply (div_le_iff₀ hR).mpr
    exact hBM.trans (le_mul_of_one_le_right hK hR1)
  linarith

end RWZ
