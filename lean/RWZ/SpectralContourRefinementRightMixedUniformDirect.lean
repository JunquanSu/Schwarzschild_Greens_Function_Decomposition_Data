import RWZ.SpectralContourRefinementRightMixedUniformEnvelope
import RWZ.SpectralContourRefinementRightMixedFinite

namespace RWZ.SpectralContourRefinement.RightMixed
open Real Complex Set Filter MeasureTheory ExteriorJost
open scoped Topology

private theorem direct_factor (p : Parity) (ell : ℕ) (σ T X Y : ℝ) (s : ℂ) :
    Complex.exp (s*(T:ℂ))*RightJost.directSplit p ell σ s X Y=
      Complex.exp (s*((T-|X-Y|:ℝ):ℂ))*
        (rightDirectArcEnvelope p ell (-σ) (-s) (min X Y)*rightDirectArcEnvelope p ell σ s (max X Y))/(-2*s) := by
  have he : Complex.exp (s*(T:ℂ))*Complex.exp (s*(min X Y:ℝ))*Complex.exp ((-s)*(max X Y:ℝ))=
      Complex.exp (s*((T-|X-Y|:ℝ):ℂ)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    have hm := max_sub_min_eq_abs' X Y
    have hc := congrArg Complex.ofReal (show T+min X Y-max X Y=T-|X-Y| by linarith)
    push_cast at hc ⊢
    linear_combination s*hc
  unfold RightJost.directSplit
  rw [right_direct_arc_value_factor,right_direct_arc_value_factor]
  simp only [neg_neg]
  calc
    _ = (Complex.exp (s*(T:ℂ))*Complex.exp (s*(min X Y:ℝ))*Complex.exp ((-s)*(max X Y:ℝ)))*
      (rightDirectArcEnvelope p ell (-σ) (-s) (min X Y)*rightDirectArcEnvelope p ell σ s (max X Y))/(-2*s) := by ring
    _ = _ := by rw [he]

/-- Actual direct kernel bound at ALL large closed-bank frequencies. Its
lower-half-plane decay involves T-|X-Y|, not the FULL NIA time criterion. -/
theorem actual_direct_point_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    ∃ C : ℝ,0<C ∧ ∀ (T σ : ℝ),(σ=1 ∨ σ= -1) → ∀ k : ℂ,
      1≤‖k‖ → 0≤σ*k.re →
        ‖RightJost.directFrequencyIntegrand p ell σ T X Y k‖≤
          C/‖k‖*Real.exp ((T-|X-Y|)*k.im) := by
  obtain ⟨B,K,hB,hK,hb⟩ := actual_envelope_uniform p ell hell (min X Y) (lt_min hX hY)
  obtain ⟨D,L,hD,hL,hd⟩ := actual_envelope_uniform p ell hell (max X Y) (lt_max_of_lt_left hX)
  let C:=B*D/2+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro T σ hσ k hn hbank
  let s : ℂ:= -I*k
  have hsn : ‖s‖=‖k‖ := by simp [s]
  have h1 : 1≤‖s‖ := by rwa [hsn]
  have hpos : 0<‖s‖ := zero_lt_one.trans_le h1
  have hds : 0≤(damping s σ).re := by rw [show (damping s σ).re=σ*k.re from right_direct_arc_damping_re k σ];exact hbank
  have hdm : 0≤(damping (-s) (-σ)).re := by rwa [RightJost.opposite_damping]
  have hf := (hb (-s) (by simpa only [norm_neg] using h1) (-σ) (RightJost.opposite_direction hσ) hdm).1
  have hg := (hd s h1 σ hσ hds).1
  change ‖Complex.exp (s*(T:ℂ))*RightJost.directSplit p ell σ s X Y‖≤_
  rw [direct_factor,norm_div,norm_mul,norm_mul,Complex.norm_exp]
  have hden : ‖(-2:ℂ)*s‖=2*‖s‖ := by simp
  rw [hden]
  have he : (s*((T-|X-Y|:ℝ):ℂ)).re=(T-|X-Y|)*k.im := by simp [s,Complex.mul_re];ring
  rw [he]
  calc
    _ ≤ (Real.exp ((T-|X-Y|)*k.im)*B*D)/(2*‖s‖) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ = (Real.exp ((T-|X-Y|)*k.im)*‖rightDirectArcEnvelope p ell (-σ) (-s) (min X Y)‖)*
            ‖rightDirectArcEnvelope p ell σ s (max X Y)‖ := by ring
        _ ≤ (Real.exp ((T-|X-Y|)*k.im)*B)*D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le) hg (norm_nonneg _) (by positivity)
    _ = (B*D/2)/‖s‖*Real.exp ((T-|X-Y|)*k.im) := by ring
    _ ≤ C/‖s‖*Real.exp ((T-|X-Y|)*k.im) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp [C];linarith) hpos.le) (Real.exp_pos _).le
    _ = _ := by rw [hsn]

end RWZ.SpectralContourRefinement.RightMixed
