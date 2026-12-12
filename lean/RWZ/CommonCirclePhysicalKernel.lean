import RWZ.CommonCirclePhysicalRW

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem common_circle_incoming_arc_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (X : ℝ) : (ContinuedUP.incoming p ell hell s).value X=
      canonicalHorizon (horizonArcExpansion p ell hell) s X := by cases p <;> rfl

theorem actual_fullW_circle_from_separation (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {s : ℂ} (hs : s≠0)
    (hA : 1/4≤‖PhysicalIncidence.Ainc p ell hell σ s‖) :
    ‖s‖/2≤‖ContinuedUP.fullW p ell hell σ s‖ ∧
    ContinuedUP.fullW p ell hell σ s≠0 ∧
    ‖(ContinuedUP.fullW p ell hell σ s)⁻¹‖≤2/‖s‖ := by
  have hn : 0<‖s‖ := norm_pos_iff.mpr hs
  have hw : ‖ContinuedUP.fullW p ell hell σ s‖=
      ‖PhysicalIncidence.Ainc p ell hell σ s‖*(2*‖s‖) := by
    rw [PhysicalIncidence.fullW_eq_incidence p ell hell σ hs,norm_mul,norm_mul]
    norm_num
  have hl : ‖s‖/2≤‖ContinuedUP.fullW p ell hell σ s‖ := by rw [hw];nlinarith only [mul_le_mul_of_nonneg_right hA hn.le]
  have hp : 0<‖ContinuedUP.fullW p ell hell σ s‖ := lt_of_lt_of_le (by positivity) hl
  refine ⟨hl,norm_pos_iff.mp hp,?_⟩
  rw [norm_inv]
  calc
    _≤1/(‖s‖/2) := by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hn) hl
    _=2/‖s‖ := by field_simp

theorem absolute_min_max_sum (X Y : ℝ) : |min X Y|+|max X Y|=|X|+|Y| := by
  by_cases h : X≤Y
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),add_comm]

/-- Actual full Green bound on BOTH lower banks and all sufficiently large
common circles, for every finite pair of source/observer positions. The
incidence lower bound is derived rather than supplied as a hypothesis. -/
theorem actual_RW_full_green_lower_circles (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → ‖k‖=goodRadius n → ∀ X Y : ℝ,
      ContinuedUP.fullW .axial ell hell σ (-Complex.I*k)≠0 ∧
      ‖ContinuedUP.green .axial ell hell σ (-Complex.I*k) X Y‖≤
        C/‖k‖*Real.exp (|k.im| *(|X|+|Y|)) := by
  obtain ⟨H,hH,JH,hbH⟩ := jost_circle_bounds_horizon_rows .axial ell hell
  obtain ⟨U,hU,JU,hbU⟩ := jost_circle_bounds_UP_rows .axial ell hell
  refine ⟨2*H*U,by positivity,?_⟩
  filter_upwards [actual_RW_lower_circle_separation ell hell,eventually_ge_atTop JH,
    eventually_ge_atTop JU] with n hn hjH hjU
  intro σ k hσ him hre hkn X Y
  let s : ℂ := -Complex.I*k
  have hsn : ‖s‖=‖k‖ := by simp [s,norm_mul]
  have hs : ‖s‖=goodRadius n := hsn.trans hkn
  have hs0 : s≠0 := norm_pos_iff.mp (by rw [hs];exact good_radius_positive n)
  have hd : 0≤(ExteriorJost.damping s σ).re := by
    rw [show (ExteriorJost.damping s σ).re=σ*k.re by exact right_direct_arc_damping_re k σ]
    exact hre
  have hsep := hn σ k hσ him hre hkn
  have hw := actual_fullW_circle_from_separation .axial ell hell σ hs0 hsep.1
  have hh := (hbH n hjH s hs (min X Y)).1
  rw [←common_circle_incoming_arc_identity] at hh
  have hu := (hbU n hjU s hs σ hσ hd (max X Y)).1
  refine ⟨hw.2.1,?_⟩
  rw [ContinuedUP.green_quotient,div_eq_mul_inv,norm_mul,norm_mul]
  calc
    _≤(H*Real.exp (|s.re| *|min X Y|))*(U*Real.exp (|s.re| *|max X Y|))*(2/‖s‖) :=
      mul_le_mul (mul_le_mul hh hu (norm_nonneg _) (by positivity)) hw.2.2
        (norm_nonneg _) (by positivity)
    _=(2*H*U)/‖k‖*Real.exp (|k.im| *(|X|+|Y|)) := by
      rw [hsn]
      have hreS : s.re=k.im := by simp [s,Complex.mul_re]
      rw [hreS]
      calc
        _=(2*H*U)/‖k‖*(Real.exp (|k.im| * |min X Y|)*Real.exp (|k.im| * |max X Y|)) := by ring
        _=_ := by rw [←Real.exp_add,←mul_add,absolute_min_max_sum]

end RWZ
