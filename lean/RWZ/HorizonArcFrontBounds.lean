import RWZ.HorizonArcFrontUpper

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

/-- Actual canonical pair tends uniformly to one on every complete circle.
The printed constant is K_min*B_max+K_max from the frozen physical bounds. -/
theorem horizon_arc_front_pair_error (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
      ‖horizonArcEnvelope p ell hell s (min X Y)*
        horizonArcEnvelope p ell hell (-s) (max X Y)-1‖ ≤ E/goodRadius j := by
  obtain ⟨B,K,K1,hB,hK,hK1,hF⟩ := horizon_arc_physical_envelope p ell hell (min X Y)
    ((min_le_left X Y).trans_lt hX)
  obtain ⟨D,L,L1,hD,hL,hL1,hG⟩ := horizon_arc_physical_envelope p ell hell (max X Y) (max_lt hX hY)
  refine ⟨K*D+L,by positivity,?_⟩
  intro j s hs
  have hf := hF j s hs
  have hg := hG j (-s) (by simpa only [norm_neg] using hs)
  let F := horizonArcEnvelope p ell hell s (min X Y)
  let G := horizonArcEnvelope p ell hell (-s) (max X Y)
  have he : F*G-1 = (F-1)*G+(G-1) := by ring
  change ‖F*G-1‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖F-1‖*‖G‖+‖G-1‖ := by simpa only [norm_mul] using norm_add_le ((F-1)*G) (G-1)
    _ ≤ (K/goodRadius j)*D+L/goodRadius j :=
      add_le_add (mul_le_mul hf.2.1 hg.1 (norm_nonneg _) (div_nonneg hK (good_radius_positive j).le)) hg.2.1
    _ = _ := by ring

/-- The lower front density is uniformly -1/2 plus a proved O(1/R_j).
This is before multiplying by the inverse-transform factor 1/(2pi). -/
theorem horizon_arc_front_lower_pointwise (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ θ : ℝ,
      ‖horizonArcDirectDensity p ell hell j |X-Y| X Y θ-(-(1/2:ℂ))‖ ≤ C/goodRadius j := by
  obtain ⟨E,hE,hb⟩ := horizon_arc_front_pair_error p ell hell X Y hX hY
  refine ⟨E/2,by positivity,?_⟩
  intro j θ
  have hh := hb j (horizonArcLowerS j θ) (horizon_arc_lower_norm j θ)
  rw [horizon_arc_direct_density_factor,sub_self,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,mul_one]
  have he (F G : ℂ) : -(1/2:ℂ)*F*G-(-(1/2:ℂ)) = -(1/2:ℂ)*(F*G-1) := by ring
  rw [he,norm_mul]
  norm_num only [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
  calc
    _ ≤ (1/2:ℝ)*(E/goodRadius j) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

/-- The upper orientation reverses the front sign with the SAME error bound. -/
theorem horizon_arc_front_upper_pointwise (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ θ : ℝ,
      ‖horizonArcFrontUpperDensity p ell hell j |X-Y| X Y θ-(1/2:ℂ)‖ ≤ C/goodRadius j := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_front_lower_pointwise p ell hell X Y hX hY
  refine ⟨C,hC,?_⟩
  intro j θ
  rw [horizon_arc_front_upper_neg_lower]
  have he (z : ℂ) : -z-(1/2:ℂ) = -(z-(-(1/2:ℂ))) := by ring
  rw [he,norm_neg]
  exact hb j (-θ)

theorem horizon_arc_front_constant_integral (a : ℂ) :
    (∫ _θ in (0:ℝ)..π, a) = (π:ℂ)*a := by
  simp [Complex.real_smul]

/-- A quantitative integral comparison; all physical bounds are discharged
by the preceding actual-pair theorems in the final exports. -/
theorem horizon_arc_front_integral_error {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 π)
    (a : ℂ) {C : ℝ} (j : ℕ) (hb : ∀ θ : ℝ, ‖f θ-a‖ ≤ C/goodRadius j) :
    ‖(∫ θ in (0:ℝ)..π, f θ)-(π:ℂ)*a‖ ≤ C*π/goodRadius j := by
  rw [← horizon_arc_front_constant_integral a,← integral_sub hf intervalIntegrable_const]
  calc
    _ ≤ (C/goodRadius j)*|π-0| :=
      norm_integral_le_of_norm_le_const (fun θ _ => hb θ)
    _ = _ := by rw [sub_zero,abs_of_pos pi_pos]; ring

theorem horizon_arc_front_integral_limit {f : ℕ → ℝ → ℂ}
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 π) (a : ℂ) {C : ℝ}
    (hb : ∀ j : ℕ, ∀ θ : ℝ, ‖f j θ-a‖ ≤ C/goodRadius j) :
    Tendsto (fun j => ∫ θ in (0:ℝ)..π, f j θ) atTop (𝓝 ((π:ℂ)*a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (fun j => horizon_arc_front_integral_error (hf j) a j (hb j)))
  exact good_radius_atTop.const_div_atTop (C*π)

/-- Actual physical lower direct wavefront, with the clockwise sign. -/
theorem horizon_arc_front_direct_lower (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcDirectDensity p ell hell j |X-Y| X Y θ) atTop (𝓝 (-(π/2:ℂ))) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_front_lower_pointwise p ell hell X Y hX hY
  have ht := horizon_arc_front_integral_limit
    (fun j => (horizon_arc_direct_density_continuous p ell hell j |X-Y| X Y hX hY).intervalIntegrable 0 π)
    (-(1/2:ℂ)) hb
  convert ht using 1 <;> ring

/-- Actual physical upper direct wavefront, with the counterclockwise sign. -/
theorem horizon_arc_front_direct_upper (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcFrontUpperDensity p ell hell j |X-Y| X Y θ) atTop (𝓝 (π/2:ℂ)) := by
  obtain ⟨C,hC,hb⟩ := horizon_arc_front_upper_pointwise p ell hell X Y hX hY
  have ht := horizon_arc_front_integral_limit
    (fun j => (horizon_arc_front_upper_continuous p ell hell j |X-Y| X Y hX hY).intervalIntegrable 0 π)
    (1/2:ℂ) hb
  convert ht using 1 <;> ring

end RWZ
