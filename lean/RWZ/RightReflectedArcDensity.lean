import RWZ.RightReflectedArcParameter

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

noncomputable def rightReflectedArcBranchDensity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (rightDirectArcS 1 j θ*(T:ℂ))*
    RightJost.reflectedSplit p ell hell σ (rightDirectArcS 1 j θ) X Y*(-rightDirectArcS 1 j θ)

noncomputable def rightReflectedArcDensity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  rightReflectedArcBranchDensity p ell hell (rightDirectArcBank (rightDirectArcK 1 j θ)) j T X Y θ

theorem right_reflected_arc_branch_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (j : ℕ) (T X Y θ : ℝ) :
    rightReflectedArcBranchDensity p ell hell σ j T X Y θ =
      (1/2:ℂ)*Complex.exp (rightDirectArcS 1 j θ*((T-X-Y):ℝ))*
        (RightJost.connectionB p ell hell σ (rightDirectArcS 1 j θ)/
          RightJost.connectionA p ell hell σ (rightDirectArcS 1 j θ))*
        rightDirectArcEnvelope p ell σ (rightDirectArcS 1 j θ) X*
        rightDirectArcEnvelope p ell σ (rightDirectArcS 1 j θ) Y := by
  let s := rightDirectArcS 1 j θ
  have hs : s ≠ 0 := horizon_arc_circle_nonzero j s (right_direct_arc_s_norm 1 j θ)
  have hex : Complex.exp (s*(T:ℂ))*Complex.exp (-s*(X:ℂ))*Complex.exp (-s*(Y:ℂ)) =
      Complex.exp (s*((T-X-Y):ℝ)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc (q f g e : ℂ) : e*(q*f*g/(-2*s))*(-s) = (1/2:ℂ)*e*q*f*g := by
    field_simp [hs]
    <;> ring
  unfold rightReflectedArcBranchDensity RightJost.reflectedSplit
  rw [hc,right_direct_arc_value_factor,right_direct_arc_value_factor,←hex]
  ring

/-- The actual physical full upper density splits into the two constructed
components for every strict upper angle. No A or source premise is supplied. -/
theorem right_reflected_arc_physical_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (j : ℕ) (T X Y θ : ℝ) (hX : 0 < X) (hY : 0 < Y) (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    let s := rightDirectArcS 1 j θ
    ∃ hs : 0 < s.re,
      Complex.exp (s*(T:ℂ))*upperPhysicalKernel p ell hell s hs X Y*(-s) =
        rightDirectArcDensity p ell 1 j T X Y θ+rightReflectedArcDensity p ell hell j T X Y θ := by
  dsimp only
  have hs : 0 < (rightDirectArcS 1 j θ).re := by
    rw [right_direct_arc_s_real (Or.inl rfl),one_mul]
    exact mul_pos (good_radius_positive j) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  refine ⟨hs,?_⟩
  rw [RightJost.physical_split p ell hell (right_direct_arc_bank_direction (rightDirectArcK 1 j θ)) hs
    (right_direct_arc_bank_damping _) hX hY]
  unfold rightDirectArcDensity rightDirectArcBranchDensity rightReflectedArcDensity rightReflectedArcBranchDensity
  simp only [Complex.ofReal_one,neg_mul,one_mul,rightDirectArcSplitK,rightDirectArcSplit]
  ring

/-- Actual high-frequency reflected density has the strict geometric gap.
All bounds also cover the exact nonzero frequency endpoints via Locke. -/
theorem right_reflected_arc_density_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y a : ℝ) (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 ≤ C ∧ ∀ j : ℕ, R0 ≤ goodRadius j →
      ∀ θ ∈ Icc (0:ℝ) Real.pi,
      ‖rightReflectedArcDensity p ell hell j T X Y θ‖ ≤
        C*Real.exp (-((X+Y-T-2*a)*goodRadius j)*Real.sin θ) := by
  obtain ⟨R0,C,hR0,hC,hc⟩ := right_reflected_arc_ratio_bound p ell hell a ha
  obtain ⟨B,K,hB,hK,hXv⟩ := right_direct_arc_envelope_bound p ell hell X hX
  obtain ⟨D,L,hD,hL,hYv⟩ := right_direct_arc_envelope_bound p ell hell Y hY
  refine ⟨R0,C*B*D/2,hR0,by positivity,?_⟩
  intro j hj θ hθ
  let s := rightDirectArcS 1 j θ
  let σ := rightDirectArcBank (rightDirectArcK 1 j θ)
  have hs : ‖s‖ = goodRadius j := right_direct_arc_s_norm 1 j θ
  have hre : 0 ≤ s.re := by
    rw [right_direct_arc_s_real (Or.inl rfl),one_mul]
    exact mul_nonneg (good_radius_positive j).le (Real.sin_nonneg_of_mem_Icc hθ)
  have hσ := right_direct_arc_bank_direction (rightDirectArcK 1 j θ)
  have hd : 0 ≤ (damping s σ).re := right_direct_arc_bank_damping _
  have hr := (hc j hj s hs hre σ hσ hd).2.2
  rw [norm_div] at hr
  have hx := (hXv j s hs σ hσ hd).1
  have hy := (hYv j s hs σ hσ hd).1
  unfold rightReflectedArcDensity
  rw [right_reflected_arc_branch_factor,norm_mul,norm_mul,norm_mul,norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  have he : ‖Complex.exp (s*((T-X-Y):ℝ))‖*Real.exp (2*s.re*a) =
      Real.exp (-((X+Y-T-2*a)*goodRadius j)*Real.sin θ) := by
    rw [Complex.norm_exp,←Real.exp_add]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [right_direct_arc_s_real (Or.inl rfl),one_mul]
    congr 1
    ring
  calc
    _ ≤ (((1/2:ℝ)*‖Complex.exp (s*((T-X-Y):ℝ))‖)*(C*Real.exp (2*s.re*a))*B)*D :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hx (norm_nonneg _) (by positivity))
        hy (norm_nonneg _) (by positivity)
    _ = _ := by rw [show (((1/2:ℝ)*‖Complex.exp (s*((T-X-Y):ℝ))‖)*(C*Real.exp (2*s.re*a))*B)*D =
        (C*B*D/2)*(‖Complex.exp (s*((T-X-Y):ℝ))‖*Real.exp (2*s.re*a)) by ring,he]

end RWZ
