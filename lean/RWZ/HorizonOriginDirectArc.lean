import RWZ.HorizonOriginDirectPole

namespace RWZ.HorizonOriginDirect
open Set Filter Complex Real MeasureTheory ASFrequencyIndentation ExteriorJost
open scoped Topology

noncomputable def side (upper : Bool) : ℝ := if upper then -1 else 1

/-- Both paths run LEFT to RIGHT. Upper is clockwise and lower is
counterclockwise, exactly as the manuscript origin-term convention. -/
noncomputable def originArcLeft (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y r : ℝ) : ℂ :=
  ∫ θ in Real.pi..(0:ℝ),density (weightedDirectK p ell hell T X Y) 0 (side upper) r θ

theorem origin_arc_reverse (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y r : ℝ) :
    originArcLeft p ell hell upper T X Y r=
      -arcIntegral (weightedDirectK p ell hell T X Y) 0 (side upper) r :=
  intervalIntegral.integral_symm 0 Real.pi

/-- The ACTUAL horizon DIRECT k-origin half-circles. Genuine
integrability, true static coefficient and path orientation are proved;
no desired pole/bound/origin conclusion is supplied as a premise. -/
theorem actual_origin_half_arc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (upper : Bool) (T X Y : ℝ) :
    (∀ᶠ r : ℝ in 𝓝[>] 0,IntervalIntegrable
      (density (weightedDirectK p ell hell T X Y) 0 (side upper) r) volume Real.pi 0) ∧
    Tendsto (originArcLeft p ell hell upper T X Y) (𝓝[>] 0)
      (𝓝 ((if upper then -(Real.pi:ℂ)/2 else (Real.pi:ℂ)/2)*sourceProduct p ell X Y)) := by
  have hσ : side upper=1 ∨ side upper= -1 := by cases upper <;> simp [side]
  have he : numeratorK p ell hell T X Y =ᶠ[𝓝[rayDampingDomain (side upper)] (0:ℂ)]
      (fun k => (k-0)*weightedDirectK p ell hell T X Y k) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk0 : k≠0 := by intro hz; simp [hz,rayDampingDomain,damping,speed] at hk
    simpa only [sub_zero] using actual_numerator_identity p ell hell T X Y hk0
  have ht := arc_of_analytic_numerator (by simp : (0:ℂ).im=0) hσ
    (actual_numerator_analytic p ell hell T X Y) he
  refine ⟨ht.1.mono (fun r hr => hr.symm),?_⟩
  have heq : -((Real.pi:ℂ)*(-((side upper:ℂ)*Complex.I))*numeratorK p ell hell T X Y 0)=
      (if upper then -(Real.pi:ℂ)/2 else (Real.pi:ℂ)/2)*sourceProduct p ell X Y := by
    rw [actual_numerator_at_zero]
    cases upper <;> simp only [side,Bool.false_eq_true,↓reduceIte,Complex.ofReal_neg,
      Complex.ofReal_one,one_mul,neg_mul,neg_neg] <;> ring_nf <;> simp <;> ring
  have hl := ht.2.neg
  rw [heq] at hl
  exact hl.congr' (Eventually.of_forall (fun r => (origin_arc_reverse p ell hell upper T X Y r).symm))

noncomputable def originDifference (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y r : ℝ) : ℂ :=
  originArcLeft p ell hell true T X Y r-originArcLeft p ell hell false T X Y r

theorem actual_origin_difference (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (originDifference p ell hell T X Y) (𝓝[>] 0)
      (𝓝 (-(Real.pi:ℂ)*sourceProduct p ell X Y)) := by
  have h := (actual_origin_half_arc p ell hell true T X Y).2.sub
    (actual_origin_half_arc p ell hell false T X Y).2
  simp only [Bool.false_eq_true,↓reduceIte] at h
  have he : -(Real.pi:ℂ)/2*sourceProduct p ell X Y-
      (Real.pi:ℂ)/2*sourceProduct p ell X Y=-(Real.pi:ℂ)*sourceProduct p ell X Y := by ring
  rw [he] at h
  exact h

/-- The direct contribution to (upper-lower)/(2pi) is finite and
nonzero. Cancellation with the actual reflected/full kernel is separate. -/
theorem actual_origin_contact (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun r : ℝ => originDifference p ell hell T X Y r/(2*(Real.pi:ℂ)))
      (𝓝[>] 0) (𝓝 (-sourceProduct p ell X Y/2)) := by
  have h := (actual_origin_difference p ell hell T X Y).div_const (2*(Real.pi:ℂ))
  have he : -(Real.pi:ℂ)*sourceProduct p ell X Y/(2*(Real.pi:ℂ))=
      -sourceProduct p ell X Y/2 := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  rw [he] at h
  exact h

theorem actual_origin_contact_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    -sourceProduct p ell X Y/2≠0 :=
  div_ne_zero (neg_ne_zero.mpr (actual_source_product_nonzero p ell hell X Y)) (by norm_num)

end RWZ.HorizonOriginDirect
