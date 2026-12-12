import RWZ.SpectralContourRefinementLeftContactLowerL1

namespace RWZ.SpectralContourRefinement.LeftContact
open Set Filter Complex MeasureTheory
open scoped Topology

/-- FULL actual half-circles, with the two bank assignments retained, tend
to zero by an automatic physical norm bound over the whole half-circle. -/
theorem actual_full_arc_zero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y : ℝ) :
    Tendsto (fullArc p ell hell upper T X Y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,C,hε,_,hg⟩ := actual_finite_half_split p ell hell T X Y
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0,‖fullArc p ell hell upper T X Y r‖≤C*r := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hre
    exact (hg r hr hre.le).2.2 upper
  have hz : Tendsto (fun r : ℝ=>C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).const_mul C
  exact squeeze_zero_norm' he hz

/-- Each reflected half-circle has the OPPOSITE actual static contact to
its direct companion. This is a derived physical limit, not an assigned
full-minus-direct definition of the reflected kernel. -/
theorem actual_reflected_half_contact (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y : ℝ) :
    Tendsto (reflectedArc p ell hell upper T X Y) (𝓝[>] 0)
      (𝓝 ((if upper then (Real.pi:ℂ)/2 else -(Real.pi:ℂ)/2)*HorizonOriginDirect.sourceProduct p ell X Y)) := by
  have hl := (actual_full_arc_zero p ell hell upper T X Y).sub
    (HorizonOriginDirect.actual_origin_half_arc p ell hell upper T X Y).2
  have he : (0:ℂ)-(if upper then -(Real.pi:ℂ)/2 else (Real.pi:ℂ)/2)*HorizonOriginDirect.sourceProduct p ell X Y=
      (if upper then (Real.pi:ℂ)/2 else -(Real.pi:ℂ)/2)*HorizonOriginDirect.sourceProduct p ell X Y := by
    cases upper <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
  rw [he] at hl
  apply hl.congr'
  obtain ⟨ε,_,hε,_,hg⟩ := actual_finite_half_split p ell hell T X Y
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hre
  have hs := (hg r hr hre.le).2.1 upper
  linear_combination hs

/-- RAW mixed indentation, before the external minus sign introduced when
solving the global finite Cauchy identity. Upper and lower are left-to-right. -/
noncomputable def rawMixedIndentation (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  (reflectedArc p ell hell true T X Y r+
    HorizonOriginDirect.originArcLeft p ell hell false T X Y r)/(2*(Real.pi:ℂ))

/-- The RAW mixed origin contact is POSITIVE P/2. Neither the upper
reflected arc nor the lower direct arc is discarded. No global contribution
sign or mixed finite cut identity is hidden in this theorem. -/
theorem actual_raw_mixed_contact (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (rawMixedIndentation p ell hell T X Y) (𝓝[>] 0)
      (𝓝 (HorizonOriginDirect.sourceProduct p ell X Y/2)) := by
  have h := ((actual_reflected_half_contact p ell hell true T X Y).add
    (HorizonOriginDirect.actual_origin_half_arc p ell hell false T X Y).2).div_const (2*(Real.pi:ℂ))
  simp only [Bool.false_eq_true,↓reduceIte] at h
  have he : ((Real.pi:ℂ)/2*HorizonOriginDirect.sourceProduct p ell X Y+
      (Real.pi:ℂ)/2*HorizonOriginDirect.sourceProduct p ell X Y)/(2*(Real.pi:ℂ))=
      HorizonOriginDirect.sourceProduct p ell X Y/2 := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  rw [he] at h
  exact h

theorem actual_raw_mixed_contact_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (X Y : ℝ) : HorizonOriginDirect.sourceProduct p ell X Y/2≠0 :=
  div_ne_zero (HorizonOriginDirect.actual_source_product_nonzero p ell hell X Y) (by norm_num)

/-- Same-left physical caller facade. The automatic finite split and RAW
mixed-contact limit use no desired W, regularity, integrability or contact
premise. This does not close the global mixed spectral formula. -/
theorem actual_same_left_origin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (_hX : X<0) (_hY : Y<0) :
    (∃ ε C : ℝ,0<ε ∧ 0<C ∧ ∀ r : ℝ,0<r → r≤ε →
      (∀ upper left : Bool,
        IntervalIntegrable (fullDensity p ell hell upper left T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (directDensity p ell hell upper T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (reflectedDensity p ell hell upper left T X Y r) volume (hi left) (lo left)) ∧
      (∀ upper : Bool,fullArc p ell hell upper T X Y r=
        HorizonOriginDirect.originArcLeft p ell hell upper T X Y r+reflectedArc p ell hell upper T X Y r) ∧
      (∀ upper : Bool,‖fullArc p ell hell upper T X Y r‖≤C*r)) ∧
    (∀ upper : Bool,Tendsto (reflectedArc p ell hell upper T X Y) (𝓝[>] 0)
      (𝓝 ((if upper then (Real.pi:ℂ)/2 else -(Real.pi:ℂ)/2)*HorizonOriginDirect.sourceProduct p ell X Y))) ∧
    Tendsto (rawMixedIndentation p ell hell T X Y) (𝓝[>] 0) (𝓝 (HorizonOriginDirect.sourceProduct p ell X Y/2)) ∧
    HorizonOriginDirect.sourceProduct p ell X Y/2≠0 :=
  ⟨actual_finite_half_split p ell hell T X Y,fun upper=>actual_reflected_half_contact p ell hell upper T X Y,
    actual_raw_mixed_contact p ell hell T X Y,actual_raw_mixed_contact_nonzero p ell hell X Y⟩

/-- ONE physical epsilon works for all actual upper/lower quarter paths,
including the literal lower phi=-pi UPto0 Bochner integrals. -/
theorem actual_same_radius_left_contours (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧ ∀ r : ℝ,0<r → r≤ε →
      (∀ upper left : Bool,
        IntervalIntegrable (fullDensity p ell hell upper left T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (directDensity p ell hell upper T X Y r) volume (hi left) (lo left) ∧
        IntervalIntegrable (reflectedDensity p ell hell upper left T X Y r) volume (hi left) (lo left)) ∧
      (∀ left : Bool,
        IntervalIntegrable (fun φ=>ActualFiniteSpectralContour.integrand p ell hell (bank left) T X Y
          (ASFrequencyIndentation.point 0 (-1) r φ)*ASFrequencyIndentation.tangent (-1) r φ) volume (-hi left) (-lo left) ∧
        IntervalIntegrable (fun φ=>weightedReflectedK p ell hell (bank left) T X Y
          (ASFrequencyIndentation.point 0 (-1) r φ)*ASFrequencyIndentation.tangent (-1) r φ) volume (-hi left) (-lo left)) ∧
      IntervalIntegrable (fun φ=>HorizonOriginDirect.weightedDirectK p ell hell T X Y
        (ASFrequencyIndentation.point 0 (-1) r φ)*ASFrequencyIndentation.tangent (-1) r φ) volume (-Real.pi) 0 ∧
      (∀ upper : Bool,fullArc p ell hell upper T X Y r=
        HorizonOriginDirect.originArcLeft p ell hell upper T X Y r+reflectedArc p ell hell upper T X Y r) ∧
      (∀ upper : Bool,‖fullArc p ell hell upper T X Y r‖≤C*r) := by
  obtain ⟨ε₁,C,h₁,hC,g₁⟩ := actual_finite_half_split p ell hell T X Y
  obtain ⟨ε₂,h₂,g₂⟩ := actual_lower_angle_integrable p ell hell T X Y
  refine ⟨min ε₁ ε₂,C,lt_min h₁ h₂,hC,?_⟩
  intro r hr hre
  have hF := g₁ r hr (hre.trans (min_le_left _ _))
  have hL := g₂ r hr (hre.trans (min_le_right _ _))
  exact ⟨hF.1,hL.1,hL.2,hF.2.1,hF.2.2⟩

end RWZ.SpectralContourRefinement.LeftContact
