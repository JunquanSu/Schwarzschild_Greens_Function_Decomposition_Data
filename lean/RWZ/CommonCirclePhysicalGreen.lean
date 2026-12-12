import RWZ.CommonCirclePhysicalParity

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The actual full Green source denominator is nonzero on both lower banks.
Every finite source/observer position is included, for either parity. -/
theorem actual_RWZ_full_green_lower_circles (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (σ : ℝ) (k : ℂ), (σ=1 ∨ σ= -1) →
      k.im≤0 → 0≤σ*k.re → ‖k‖=goodRadius n → ∀ X Y : ℝ,
      ContinuedUP.fullW p ell hell σ (-Complex.I*k)≠0 ∧
      ‖ContinuedUP.green p ell hell σ (-Complex.I*k) X Y‖≤
        C/‖k‖*Real.exp (|k.im| *(|X|+|Y|)) := by
  obtain ⟨H,hH,JH,hbH⟩ := jost_circle_bounds_horizon_rows p ell hell
  obtain ⟨U,hU,JU,hbU⟩ := jost_circle_bounds_UP_rows p ell hell
  refine ⟨2*H*U,by positivity,?_⟩
  filter_upwards [actual_RWZ_lower_circle_separation p ell hell,eventually_ge_atTop JH,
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
  have hw := actual_fullW_circle_from_separation p ell hell σ hs0 hsep.1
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
