import RWZ.Potential
import RWZ.UpperBornArc

namespace RWZ
open Real Set MeasureTheory Filter intervalIntegral
open scoped Topology

noncomputable def tortoise (ρ : ℝ) : ℝ := ρ+log (ρ-1)

theorem tortoise_strictMono : StrictMonoOn tortoise (Ioi 1) := by
  intro a ha b hb hab
  have ha' : 1 < a := ha
  have hl := Real.log_lt_log (by linarith : 0 < a-1) (by linarith : a-1 < b-1)
  dsimp [tortoise]
  linarith

/-- An explicit IVT bracket constructs the actual real exterior inverse. -/
theorem tortoise_surjective (X : ℝ) : ∃ ρ : ℝ, 1 < ρ ∧ tortoise ρ = X := by
  let a := 1+exp (X-1-exp X)
  let b := 1+exp X
  have ha : 1 < a := by dsimp [a]; linarith [exp_pos (X-1-exp X)]
  have hab : a ≤ b := by
    dsimp [a,b]
    have := exp_le_exp.mpr (show X-1-exp X ≤ X by linarith [exp_pos X])
    linarith
  have hcont : ContinuousOn tortoise (Icc a b) := by
    unfold tortoise
    apply continuousOn_id.add
    apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
    intro x hx
    dsimp
    linarith [hx.1]
  have hfa : tortoise a ≤ X := by
    have hea : a-1 = exp (X-1-exp X) := by dsimp [a]; ring
    dsimp [tortoise]
    rw [hea,log_exp]
    have he : exp (X-1-exp X) ≤ exp X := exp_le_exp.mpr (by linarith [exp_pos X])
    dsimp [a]
    linarith
  have hfb : X ≤ tortoise b := by
    have heb : b-1 = exp X := by dsimp [b]; ring
    dsimp [tortoise]
    rw [heb,log_exp]
    dsimp [b]
    linarith [exp_pos X]
  obtain ⟨ρ,hρ,hX⟩ := intermediate_value_Icc hab hcont ⟨hfa,hfb⟩
  exact ⟨ρ,lt_of_lt_of_le ha hρ.1,hX⟩

noncomputable def tortoiseOrderIso : (Ioi (1:ℝ)) ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun ρ : Ioi (1:ℝ) => tortoise ρ)
    (by intro a b hab; exact tortoise_strictMono a.property b.property hab)
    (by intro X; obtain ⟨ρ,hρ,hX⟩ := tortoise_surjective X; exact ⟨⟨ρ,hρ⟩,hX⟩)

noncomputable def exteriorRho (X : ℝ) : ℝ := (tortoiseOrderIso.symm X).val
noncomputable def exteriorZ (X : ℝ) : ℝ := (exteriorRho X)⁻¹

theorem exterior_rho_gt_one (X : ℝ) : 1 < exteriorRho X := (tortoiseOrderIso.symm X).property

theorem exterior_inverse (X : ℝ) : tortoise (exteriorRho X) = X := tortoiseOrderIso.apply_symm_apply X

theorem exterior_rho_continuous : Continuous exteriorRho :=
  continuous_subtype_val.comp tortoiseOrderIso.symm.continuous

theorem exterior_rho_derivative (X : ℝ) :
    HasDerivAt exteriorRho ((exteriorRho X-1)/exteriorRho X) X := by
  have hρ := exterior_rho_gt_one X
  have hd : HasDerivAt tortoise (1+(exteriorRho X-1)⁻¹) (exteriorRho X) := by
    simpa [tortoise,Function.comp_def] using
      (hasDerivAt_id (exteriorRho X)).add
        ((hasDerivAt_log (show exteriorRho X-1 ≠ 0 by linarith)).comp (exteriorRho X)
          ((hasDerivAt_id (exteriorRho X)).sub_const 1))
  have hpos : 0 < exteriorRho X-1 := by linarith
  have hn : 1+(exteriorRho X-1)⁻¹ ≠ 0 := ne_of_gt (by positivity)
  have hi := HasDerivAt.of_local_left_inverse exterior_rho_continuous.continuousAt hd hn
    (Eventually.of_forall exterior_inverse)
  have he : 1+(exteriorRho X-1)⁻¹ = exteriorRho X/(exteriorRho X-1) := by
    field_simp
  simpa only [he,inv_div] using hi

theorem exterior_z_mem (X : ℝ) : exteriorZ X ∈ Ioo 0 1 := by
  have hρ := exterior_rho_gt_one X
  dsimp [exteriorZ]
  exact ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr hρ⟩

theorem exterior_z_derivative (X : ℝ) :
    HasDerivAt exteriorZ (-(exteriorZ X)^2*(1-exteriorZ X)) X := by
  have hρ := exterior_rho_gt_one X
  have hn : exteriorRho X ≠ 0 := by linarith
  have h := (hasDerivAt_inv hn).comp X (exterior_rho_derivative X)
  convert h using 1
  dsimp [exteriorZ]
  field_simp

/-- Actual Schwarzschild axial potential on the real tortoise line. -/
noncomputable def physicalRW (L X : ℝ) : ℝ := rwPotential L (exteriorZ X)

theorem physical_rw_continuous (L : ℝ) : Continuous (physicalRW L) := by
  have hz : Continuous exteriorZ := continuous_iff_continuousAt.mpr (fun X => (exterior_z_derivative X).continuousAt)
  unfold physicalRW rwPotential
  fun_prop

theorem physical_rw_positive {L : ℝ} (hL : 6 ≤ L) (X : ℝ) : 0 < physicalRW L X :=
  rw_positive hL (exterior_z_mem X).1 (exterior_z_mem X).2

/-- Explicit antiderivative for the physical tortoise-coordinate potential. -/
theorem physical_rw_primitive (L X : ℝ) :
    HasDerivAt (fun X => -L*exteriorZ X+(3/2:ℝ)*(exteriorZ X)^2) (physicalRW L X) X := by
  have hz := exterior_z_derivative X
  have h := (hz.const_mul (-L)).add ((hz.pow 2).const_mul (3/2))
  convert h using 1
  unfold physicalRW rwPotential
  ring
end RWZ
