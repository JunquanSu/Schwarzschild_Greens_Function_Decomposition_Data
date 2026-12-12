import RWZ.RightDirectArcIntegral

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

noncomputable def rightDirectArcPair (p : Parity) (ell : ℕ) (η : ℝ) (j : ℕ) (X Y θ : ℝ) : ℂ :=
  rightDirectArcEnvelope p ell (-(rightDirectArcBank (rightDirectArcK η j θ)))
    (-rightDirectArcS η j θ) (min X Y)*
  rightDirectArcEnvelope p ell (rightDirectArcBank (rightDirectArcK η j θ))
    (rightDirectArcS η j θ) (max X Y)

theorem right_direct_arc_pair_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ B E : ℝ, 0 < B ∧ 0 ≤ E ∧ ∀ η : ℝ, ∀ j : ℕ, ∀ θ : ℝ,
      ‖rightDirectArcPair p ell η j X Y θ‖ ≤ B ∧
      ‖rightDirectArcPair p ell η j X Y θ-1‖ ≤ E/goodRadius j := by
  obtain ⟨B,K,hB,hK,hF⟩ := right_direct_arc_envelope_bound p ell hell (min X Y) (lt_min hX hY)
  obtain ⟨D,L,hD,hL,hG⟩ := right_direct_arc_envelope_bound p ell hell (max X Y) (lt_max_of_lt_left hX)
  refine ⟨B*D,K*D+L,by positivity,by positivity,?_⟩
  intro η j θ
  let σ := rightDirectArcBank (rightDirectArcK η j θ)
  let s := rightDirectArcS η j θ
  have hσ : σ = 1 ∨ σ = -1 := right_direct_arc_bank_direction _
  have hd : 0 ≤ (damping s σ).re := right_direct_arc_bank_damping _
  have hf := hF j (-s) (by simpa only [norm_neg] using right_direct_arc_s_norm η j θ)
    (-σ) (RightJost.opposite_direction hσ) (by rwa [RightJost.opposite_damping])
  have hg := hG j s (right_direct_arc_s_norm η j θ) σ hσ hd
  let F := rightDirectArcEnvelope p ell (-σ) (-s) (min X Y)
  let G := rightDirectArcEnvelope p ell σ s (max X Y)
  change ‖F*G‖ ≤ B*D ∧ ‖F*G-1‖ ≤ (K*D+L)/goodRadius j
  constructor
  · rw [norm_mul]
    exact mul_le_mul hf.1 hg.1 (norm_nonneg _) hB.le
  · rw [show F*G-1=(F-1)*G+(G-1) by ring]
    calc
      _ ≤ ‖F-1‖*‖G‖+‖G-1‖ := by simpa only [norm_mul] using norm_add_le ((F-1)*G) (G-1)
      _ ≤ (K/goodRadius j)*D+L/goodRadius j := add_le_add
        (mul_le_mul hf.2 hg.1 (norm_nonneg _) (div_nonneg hK (good_radius_positive j).le)) hg.2
      _ = _ := by ring

theorem right_direct_arc_pair_factor (p : Parity) (ell : ℕ) (η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) :
    rightDirectArcDensity p ell η j T X Y θ = ((η:ℂ)/2)*
      Complex.exp (rightDirectArcS η j θ*((T-|X-Y|):ℝ))*rightDirectArcPair p ell η j X Y θ := by
  rw [right_direct_arc_density_factor]
  unfold rightDirectArcPair
  ring

/-- Uniform actual envelope for both oriented semicircles. -/
theorem right_direct_arc_density_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, (η = 1 ∨ η = -1) → ∀ j : ℕ, ∀ θ : ℝ,
      ‖rightDirectArcDensity p ell η j T X Y θ‖ ≤
        C*Real.exp (-((η*(|X-Y|-T))*goodRadius j)*Real.sin θ) := by
  obtain ⟨B,E,hB,hE,hb⟩ := right_direct_arc_pair_bound p ell hell X Y hX hY
  refine ⟨B/2,by positivity,?_⟩
  intro η hη j θ
  have hn : ‖(η:ℂ)/2‖ = (1/2:ℝ) := by rcases hη with rfl|rfl <;> norm_num [norm_div]
  have he : ‖Complex.exp (rightDirectArcS η j θ*((T-|X-Y|):ℝ))‖ =
      Real.exp (-((η*(|X-Y|-T))*goodRadius j)*Real.sin θ) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      right_direct_arc_s_real hη]
    congr 1
    ring
  rw [right_direct_arc_pair_factor,norm_mul,norm_mul,hn,he]
  calc
    _ ≤ ((1/2:ℝ)*Real.exp (-((η*(|X-Y|-T))*goodRadius j)*Real.sin θ))*B :=
      mul_le_mul_of_nonneg_left (hb η j θ).1 (by positivity)
    _ = _ := by ring

end RWZ
