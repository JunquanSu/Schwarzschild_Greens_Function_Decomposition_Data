import RWZ.RightReflectedArcDensity

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

theorem right_reflected_arc_branch_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (j : ℕ) (T σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (S : Set ℝ)
    (hre : ∀ θ ∈ S, 0 ≤ (rightDirectArcS 1 j θ).re)
    (hd : ∀ θ ∈ S, 0 ≤ (damping (rightDirectArcS 1 j θ) σ).re)
    (hA : ∀ θ ∈ S, RightJost.connectionA p ell hell σ (rightDirectArcS 1 j θ) ≠ 0) :
    ContinuousOn (rightReflectedArcBranchDensity p ell hell σ j T X Y) S := by
  have hf := (right_direct_arc_s_continuous 1 j).continuousOn (s := S)
  have hs0 (θ : ℝ) : rightDirectArcS 1 j θ ≠ 0 :=
    horizon_arc_circle_nonzero j _ (right_direct_arc_s_norm 1 j θ)
  have hc := right_reflected_arc_coefficients_continuous p ell hell σ hσ S _ hf hre (fun θ _ => hs0 θ) hd
  have hx := (right_direct_arc_value_continuous p ell hell X hX hσ).comp hf
    (fun θ hθ => ⟨hd θ hθ,hs0 θ⟩)
  have hy := (right_direct_arc_value_continuous p ell hell Y hY hσ).comp hf
    (fun θ hθ => ⟨hd θ hθ,hs0 θ⟩)
  have hden : ∀ θ ∈ S, (-2:ℂ)*rightDirectArcS 1 j θ ≠ 0 := fun θ _ => mul_ne_zero (by norm_num) (hs0 θ)
  unfold rightReflectedArcBranchDensity RightJost.reflectedSplit
  exact ((hf.mul continuousOn_const).cexp.mul
    ((((hc.2.div hc.1 hA).mul hx).mul hy).div (continuousOn_const.mul hf) hden)).mul hf.neg

/-- Genuine closed-bank continuity, with actual high-R A nonvanishing,
includes the exact real-frequency endpoints now proved by Locke. -/
theorem right_reflected_arc_density_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ j : ℕ, R0 ≤ goodRadius j → ∀ T : ℝ,
      IntervalIntegrable (rightReflectedArcDensity p ell hell j T X Y) volume 0 Real.pi := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := right_reflected_arc_ratio_bound p ell hell 1 (by norm_num)
  refine ⟨R0,hR0,?_⟩
  intro j hj T
  have hre (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) Real.pi) : 0 ≤ (rightDirectArcS 1 j θ).re := by
    rw [right_direct_arc_s_real (Or.inl rfl),one_mul]
    exact mul_nonneg (good_radius_positive j).le (Real.sin_nonneg_of_mem_Icc hθ)
  have hleft (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) (Real.pi/2)) : θ ∈ Icc (0:ℝ) Real.pi :=
    ⟨hθ.1,by linarith [hθ.2,pi_pos]⟩
  have hright (θ : ℝ) (hθ : θ ∈ Icc (Real.pi/2) Real.pi) : θ ∈ Icc (0:ℝ) Real.pi :=
    ⟨by linarith [hθ.1,pi_pos],hθ.2⟩
  have hd := right_direct_arc_half_damping (Or.inl rfl) j
  have hAc (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) Real.pi)
      (hds : 0 ≤ (damping (rightDirectArcS 1 j θ) σ).re) :
      RightJost.connectionA p ell hell σ (rightDirectArcS 1 j θ) ≠ 0 :=
    (hb j hj _ (right_direct_arc_s_norm 1 j θ) (hre θ hθ) σ hσ hds).2.1
  have hc0 := right_reflected_arc_branch_continuous p ell hell X Y hX hY j T 1 (Or.inl rfl)
    (Icc 0 (Real.pi/2)) (fun θ hθ => hre θ (hleft θ hθ)) hd.1
      (fun θ hθ => hAc 1 (Or.inl rfl) θ (hleft θ hθ) (hd.1 θ hθ))
  have hc1 := right_reflected_arc_branch_continuous p ell hell X Y hX hY j T (-1) (Or.inr rfl)
    (Icc (Real.pi/2) Real.pi) (fun θ hθ => hre θ (hright θ hθ)) hd.2
      (fun θ hθ => hAc (-1) (Or.inr rfl) θ (hright θ hθ) (hd.2 θ hθ))
  have h0c : (0:ℝ) ≤ Real.pi/2 := by positivity
  have hcπ : Real.pi/2 ≤ Real.pi := by linarith [pi_pos]
  have hi0 : IntervalIntegrable (rightReflectedArcDensity p ell hell j T X Y) volume 0 (Real.pi/2) := by
    apply (hc0.intervalIntegrable_of_Icc h0c).congr
    rw [uIoc_of_le h0c]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold rightReflectedArcDensity
    rw [right_direct_arc_bank_left (Or.inl rfl) j ⟨hθ.1.le,hθ.2⟩]
  have hi1 : IntervalIntegrable (rightReflectedArcDensity p ell hell j T X Y) volume (Real.pi/2) Real.pi := by
    apply (hc1.intervalIntegrable_of_Icc hcπ).congr
    rw [uIoc_of_le hcπ]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    unfold rightReflectedArcDensity
    rw [right_direct_arc_bank_right (Or.inl rfl) j hθ]
  exact hi0.trans hi1

end RWZ
