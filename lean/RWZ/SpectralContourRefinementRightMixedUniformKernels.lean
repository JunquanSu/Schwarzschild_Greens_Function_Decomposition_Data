import RWZ.SpectralContourRefinementRightMixedUniformCoefficients
import RWZ.SpectralContourRefinementRightMixedFinite

namespace RWZ.SpectralContourRefinement.RightMixed
open Real Complex Set Filter MeasureTheory ExteriorJost
open scoped Topology

private theorem reflected_factor (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y : ℝ) (s : ℂ) :
    Complex.exp (s*(T:ℂ))*RightJost.reflectedSplit p ell hell σ s X Y=
      Complex.exp (s*((T-X-Y:ℝ):ℂ))*(RightJost.connectionB p ell hell σ s/RightJost.connectionA p ell hell σ s)*
        rightDirectArcEnvelope p ell σ s X*rightDirectArcEnvelope p ell σ s Y/(-2*s) := by
  have he : Complex.exp (s*(T:ℂ))*Complex.exp (-s*(X:ℂ))*Complex.exp (-s*(Y:ℂ))=
      Complex.exp (s*((T-X-Y:ℝ):ℂ)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold RightJost.reflectedSplit
  rw [right_direct_arc_value_factor,right_direct_arc_value_factor]
  calc
    _ = (Complex.exp (s*(T:ℂ))*Complex.exp (-s*(X:ℂ))*Complex.exp (-s*(Y:ℂ)))*
      (RightJost.connectionB p ell hell σ s/RightJost.connectionA p ell hell σ s)*
        rightDirectArcEnvelope p ell σ s X*rightDirectArcEnvelope p ell σ s Y/(-2*s) := by ring
    _ = _ := by rw [he]

/-- Actual G+ pointwise bound throughout the large closed UHP. The strict
margin is T<X+Y and the anchor/threshold/constants are physical outputs. -/
theorem actual_reflected_upper_point_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y T : ℝ} (hX : 0<X) (hY : 0<Y) (hT : T<X+Y) :
    ∃ R0 C κ : ℝ,1≤R0 ∧ 0<C ∧ 0<κ ∧ ∀ (σ : ℝ),(σ=1 ∨ σ= -1) →
      ∀ k : ℂ,R0≤‖k‖ → 0≤k.im → 0≤σ*k.re →
        ‖upperReflected p ell hell σ T X Y k‖≤C/‖k‖*Real.exp (-κ*k.im) := by
  let a:=(X+Y-T)/4
  have ha : 0<a := by dsimp [a];linarith
  let κ:=X+Y-T-2*a
  have hκ : 0<κ := by dsimp [κ,a];linarith
  obtain ⟨R0,C0,hR0,hC0,hRatio⟩ := actual_ratio_uniform p ell hell a ha
  obtain ⟨B,K,hB,hK,hBX⟩ := actual_envelope_uniform p ell hell X hX
  obtain ⟨D,L,hD,hL,hDY⟩ := actual_envelope_uniform p ell hell Y hY
  let C:=C0*B*D/2+1
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨R0,C,κ,hR0,hC,hκ,?_⟩
  intro σ hσ k hkn hi hd
  let s : ℂ:= -I*k
  have hsn : ‖s‖=‖k‖ := by simp [s]
  have h1 : 1≤‖s‖ := by rw [hsn];exact hR0.trans hkn
  have hpos : 0<‖s‖ := zero_lt_one.trans_le h1
  have hs : s≠0 := norm_pos_iff.mp hpos
  have hk : k≠0 := norm_pos_iff.mp (by rw [←hsn];exact hpos)
  have hre : 0≤s.re := by simpa [s] using hi
  have hds : 0≤(damping s σ).re := by rw [show (damping s σ).re=σ*k.re from right_direct_arc_damping_re k σ];exact hd
  have hRat := (hRatio s (by rw [hsn];exact hkn) hre σ hσ hds).2.2
  have hFx := (hBX s h1 σ hσ hds).1
  have hFy := (hDY s h1 σ hσ hds).1
  rw [actual_upper_reflected_coefficient p ell hell hσ hX hY T hi hk hd]
  change ‖Complex.exp (s*(T:ℂ))*RightJost.reflectedSplit p ell hell σ s X Y‖≤_
  rw [reflected_factor,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_exp]
  have hden : ‖(-2:ℂ)*s‖=2*‖s‖ := by simp
  rw [hden]
  have he : (s*((T-X-Y:ℝ):ℂ)).re=s.re*(T-X-Y) := by simp [Complex.mul_re]
  rw [he]
  have hprod : Real.exp (s.re*(T-X-Y))*‖RightJost.connectionB p ell hell σ s/RightJost.connectionA p ell hell σ s‖*
      ‖rightDirectArcEnvelope p ell σ s X‖*‖rightDirectArcEnvelope p ell σ s Y‖≤
      Real.exp (s.re*(T-X-Y))*(C0*Real.exp (2*s.re*a))*B*D := by
    exact mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left hRat (Real.exp_pos _).le) hFx (norm_nonneg _) (by positivity))
      hFy (norm_nonneg _) (by positivity)
  calc
    _ ≤ (Real.exp (s.re*(T-X-Y))*(C0*Real.exp (2*s.re*a))*B*D)/(2*‖s‖) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = (C0*B*D/2)/‖s‖*Real.exp (-κ*s.re) := by
      rw [show Real.exp (s.re*(T-X-Y))*(C0*Real.exp (2*s.re*a))=
        C0*(Real.exp (s.re*(T-X-Y))*Real.exp (2*s.re*a)) by ring,←Real.exp_add]
      have hex : s.re*(T-X-Y)+2*s.re*a= -κ*s.re := by dsimp [κ];ring
      rw [hex]
      ring
    _ ≤ C/‖s‖*Real.exp (-κ*s.re) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by dsimp [C];linarith) hpos.le) (Real.exp_pos _).le
    _ = _ := by rw [hsn];congr 2;simp [s]

end RWZ.SpectralContourRefinement.RightMixed
