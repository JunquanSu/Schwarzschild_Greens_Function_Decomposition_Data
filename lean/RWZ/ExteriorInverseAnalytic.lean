import RWZ.ExteriorInverseTail

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

theorem exterior_far_neighbor_ball {X Y : ℂ} (hX : X ∈ exteriorFarDomain)
    (hY : Y ∈ exteriorFarDomain) (hd : ‖Y-X‖ < ‖X‖/16) :
    exteriorFarRho Y ∈ closedBall X (‖X‖/4) := by
  have hy := (exterior_far_inverse Y hY).2.1
  have hn : ‖Y‖ ≤ ‖Y-X‖+‖X‖ := by simpa using norm_add_le (Y-X) X
  have ht : ‖exteriorFarRho Y-X‖ ≤ ‖exteriorFarRho Y-Y‖+‖Y-X‖ := by
    simpa using norm_add_le (exteriorFarRho Y-Y) (Y-X)
  apply mem_closedBall.mpr
  change ‖exteriorFarRho Y-X‖ ≤ ‖X‖/4
  linarith [hX.1]

theorem exterior_far_parameter_bound {X Y : ℂ} (hX : X ∈ exteriorFarDomain)
    (hY : Y ∈ exteriorFarDomain) (hd : ‖Y-X‖ < ‖X‖/16) :
    ‖exteriorFarRho X-exteriorFarRho Y‖ ≤ 2*‖X-Y‖ := by
  have hx := (exterior_far_inverse X hX).1
  have hy := (exterior_far_inverse Y hY).1
  have hbx : exteriorFarRho X ∈ closedBall X (‖X‖/4) :=
    mem_closedBall.mpr ((exterior_far_inverse X hX).2.1.trans (by have hh := norm_nonneg X; linarith))
  have hby := exterior_far_neighbor_ball hX hY hd
  have he : exteriorFarRho X-exteriorFarRho Y =
      (exteriorFarPhi X (exteriorFarRho X)-exteriorFarPhi X (exteriorFarRho Y))+(X-Y) := by
    unfold exteriorFarPhi
    linear_combination hx-hy
  have hl := exterior_far_phi_lipschitz hX hbx hby
  have hb : ‖exteriorFarRho X-exteriorFarRho Y‖ ≤
      (1/2:ℝ)*‖exteriorFarRho X-exteriorFarRho Y‖+‖X-Y‖ := by
    calc
      _ = _ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hl _)
  linarith

theorem exterior_far_continuousAt {X : ℂ} (hX : X ∈ exteriorFarDomain) :
    ContinuousAt exteriorFarRho X := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (exterior_far_domain_open.mem_nhds hX)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min δ (min (‖X‖/16) (ε/2)),lt_min hδ (lt_min (by have hh := hX.1; positivity) (by positivity)),?_⟩
  intro Y hY
  have hdδ := hY.trans_le (min_le_left _ _)
  have hd16 := hY.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdε := hY.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyD : Y ∈ exteriorFarDomain := hball (mem_ball.mpr hdδ)
  have hbound := exterior_far_parameter_bound hX hyD (by simpa only [dist_eq_norm] using hd16)
  rw [norm_sub_rev X Y] at hbound
  rw [dist_eq_norm] at hdε ⊢
  rw [norm_sub_rev (exteriorFarRho Y)]
  linarith

theorem exterior_far_derivative (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    HasDerivAt exteriorFarRho ((exteriorFarRho X-1)/exteriorFarRho X) X := by
  have hi := exterior_far_inverse X hX
  have hρ : exteriorFarRho X ≠ 0 := by
    apply norm_pos_iff.mp
    have hb := hi.2.2.2
    linarith [hX.1]
  have hρ1 : exteriorFarRho X-1 ≠ 0 := Complex.slitPlane_ne_zero hi.2.2.1
  have hl := (Complex.hasDerivAt_log hi.2.2.1).comp (exteriorFarRho X)
    ((hasDerivAt_id (exteriorFarRho X)).sub_const 1)
  have hf : HasDerivAt (fun ρ : ℂ => ρ+Complex.log (ρ-1))
      (1+(exteriorFarRho X-1)⁻¹) (exteriorFarRho X) := by
    simpa only [mul_one] using (hasDerivAt_id (exteriorFarRho X)).add hl
  have he : 1+(exteriorFarRho X-1)⁻¹ = exteriorFarRho X/(exteriorFarRho X-1) := by field_simp
  have hn : 1+(exteriorFarRho X-1)⁻¹ ≠ 0 := by rw [he]; exact div_ne_zero hρ hρ1
  have hh := HasDerivAt.of_local_left_inverse (exterior_far_continuousAt hX) hf hn
    (show ∀ᶠ Y in 𝓝 X, exteriorFarRho Y+Complex.log (exteriorFarRho Y-1) = Y from
      (show ∀ᶠ Y in 𝓝 X, Y ∈ exteriorFarDomain from exterior_far_domain_open.mem_nhds hX).mono
        (fun Y hY => (exterior_far_inverse Y hY).1))
  simpa only [he,inv_div] using hh

theorem exterior_far_analytic : AnalyticOnNhd ℂ exteriorFarRho exteriorFarDomain := by
  apply DifferentiableOn.analyticOnNhd _ exterior_far_domain_open
  intro X hX
  exact (exterior_far_derivative X hX).differentiableAt.differentiableWithinAt

theorem exterior_far_sector_threshold :
    ∃ R : ℝ, 8 < R ∧ ∀ X : ℂ, R ≤ ‖X‖ → exteriorFarSector X → X ∈ exteriorFarDomain := by
  obtain ⟨R,hR,hlog⟩ := exterior_far_log_threshold
  exact ⟨R,hR,fun X hX hsector => ⟨hR.trans_le hX,hlog ‖X‖ hX,hsector⟩⟩

theorem exterior_far_vertical_cone :
    ∃ R : ℝ, 8 < R ∧ ∀ X : ℂ, R ≤ |X.im| → |X.re| ≤ |X.im|/2 → X ∈ exteriorFarDomain := by
  obtain ⟨R,hR,hdom⟩ := exterior_far_sector_threshold
  refine ⟨R,hR,?_⟩
  intro X hXi hXr
  have hn : R ≤ ‖X‖ := hXi.trans (Complex.abs_im_le_norm X)
  apply hdom X hn
  right
  have ht := Complex.norm_le_abs_re_add_abs_im X
  linarith

end RWZ
