import RWZ.BesselBoundsStrips

/-! Actual neighboring logarithmic charts. The sheet is part of the definition;
DLMF10.34.5 fixes the continued K sign. The frozen exact lift identities,
not a same-path frequency flip, supply the sheet transfer. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

inductive BesselBoundsSheet where
  | below | principal | above
  deriving DecidableEq

noncomputable def besselBoundsSheetOffset : BesselBoundsSheet → ℂ
  | .below => -(2 * Real.pi * Complex.I)
  | .principal => 0
  | .above => 2 * Real.pi * Complex.I

noncomputable def besselBoundsSheetState (sheet : BesselBoundsSheet) (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log z + besselBoundsSheetOffset sheet) / 2) *
    besselK1CanonicalLogLift (Complex.log z + besselBoundsSheetOffset sheet)

noncomputable def besselBoundsSheetSign : BesselBoundsSheet → ℂ
  | .principal => 1
  | _ => -1

noncomputable def besselBoundsSheetMix : BesselBoundsSheet → ℂ
  | .below => 2 * Real.pi * Complex.I
  | .principal => 0
  | .above => -(2 * Real.pi * Complex.I)

theorem bessel_bounds_canonical_backward_jump (w : ℂ) :
    besselK1CanonicalLogLift (w - 2 * Real.pi * Complex.I) =
      besselK1CanonicalLogLift w - (2 * Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  have h := bessel_K1_canonical_full_jump (w - 2 * Real.pi * Complex.I)
  have he : Complex.exp (w - 2 * Real.pi * Complex.I) = Complex.exp w := by
    rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [sub_add_cancel, he] at h
  linear_combination -h

theorem bessel_bounds_sheet_state_identity (sheet : BesselBoundsSheet) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    besselBoundsSheetState sheet z =
      besselBoundsSheetSign sheet * besselBoundsState true z +
        besselBoundsSheetMix sheet * besselBoundsState false z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hplus : Complex.exp ((Complex.log z + 2 * Real.pi * Complex.I) / 2) =
      -besselSecondSqrt z := by
    rw [add_div, show (2 * (Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rfl
  have hminus : Complex.exp ((Complex.log z - 2 * Real.pi * Complex.I) / 2) =
      -besselSecondSqrt z := by
    rw [sub_div, show (2 * (Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rfl
  cases sheet
  · change Complex.exp ((Complex.log z - 2 * Real.pi * Complex.I) / 2) *
        besselK1CanonicalLogLift (Complex.log z - 2 * Real.pi * Complex.I) = _
    rw [hminus, bessel_bounds_canonical_backward_jump, bessel_K1_canonical_lift_principal hz,
      Complex.exp_log hn]
    dsimp [besselBoundsSheetSign, besselBoundsSheetMix, besselBoundsState, besselBoundsRaw]
    ring
  · simp [besselBoundsSheetState, besselBoundsSheetOffset, besselBoundsSheetSign,
      besselBoundsSheetMix, besselBoundsState, besselBoundsRaw, besselSecondSqrt,
      bessel_K1_canonical_lift_principal hz]
  · change Complex.exp ((Complex.log z + 2 * Real.pi * Complex.I) / 2) *
        besselK1CanonicalLogLift (Complex.log z + 2 * Real.pi * Complex.I) = _
    rw [hplus, bessel_K1_canonical_full_jump, bessel_K1_canonical_lift_principal hz,
      Complex.exp_log hn]
    dsimp [besselBoundsSheetSign, besselBoundsSheetMix, besselBoundsState, besselBoundsRaw]
    ring

theorem bessel_bounds_sheet_sign_norm (sheet : BesselBoundsSheet) :
    ‖besselBoundsSheetSign sheet‖ = 1 := by
  cases sheet <;> norm_num [besselBoundsSheetSign]

theorem bessel_bounds_sheet_hasDerivAt (sheet : BesselBoundsSheet) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselBoundsSheetState sheet)
      (besselBoundsSheetSign sheet * deriv (besselBoundsState true) z +
        besselBoundsSheetMix sheet * deriv (besselBoundsState false) z) z := by
  have h := (((bessel_bounds_state_analytic true z hz).differentiableAt.hasDerivAt).const_mul
    (besselBoundsSheetSign sheet)).add
    (((bessel_bounds_state_analytic false z hz).differentiableAt.hasDerivAt).const_mul
      (besselBoundsSheetMix sheet))
  apply h.congr_of_eventuallyEq
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact bessel_bounds_sheet_state_identity sheet hw

noncomputable def besselBoundsSheetConstant (sheet : BesselBoundsSheet) (A : ℝ) : ℝ :=
  besselBoundsStripConstant true A + ‖besselBoundsSheetMix sheet‖ * besselBoundsStripConstant false A

theorem bessel_bounds_actual_sheet_rows (sheet : BesselBoundsSheet) {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselBoundsSheetState sheet z‖ ≤ besselBoundsSheetConstant sheet A ∧
      ‖deriv (besselBoundsSheetState sheet) z‖ ≤ besselBoundsSheetConstant sheet A := by
  have hz := bessel_bounds_strip_slit hy
  have hK := bessel_bounds_actual_strip_rows true hy hx
  have hI := bessel_bounds_actual_strip_rows false hy hx
  constructor
  · rw [bessel_bounds_sheet_state_identity sheet hz]
    calc
      _ ≤ ‖besselBoundsSheetSign sheet * besselBoundsState true z‖ +
          ‖besselBoundsSheetMix sheet * besselBoundsState false z‖ := norm_add_le _ _
      _ = ‖besselBoundsState true z‖ + ‖besselBoundsSheetMix sheet‖ *
          ‖besselBoundsState false z‖ := by rw [norm_mul, norm_mul, bessel_bounds_sheet_sign_norm, one_mul]
      _ ≤ besselBoundsSheetConstant sheet A :=
        add_le_add hK.1 (mul_le_mul_of_nonneg_left hI.1 (norm_nonneg _))
  · rw [(bessel_bounds_sheet_hasDerivAt sheet hz).deriv]
    calc
      _ ≤ ‖besselBoundsSheetSign sheet * deriv (besselBoundsState true) z‖ +
          ‖besselBoundsSheetMix sheet * deriv (besselBoundsState false) z‖ := norm_add_le _ _
      _ = ‖deriv (besselBoundsState true) z‖ + ‖besselBoundsSheetMix sheet‖ *
          ‖deriv (besselBoundsState false) z‖ := by rw [norm_mul, norm_mul, bessel_bounds_sheet_sign_norm, one_mul]
      _ ≤ besselBoundsSheetConstant sheet A :=
        add_le_add hK.2 (mul_le_mul_of_nonneg_left hI.2 (norm_nonneg _))

/-- Positive/negative half-circuits, with destination -z and base chart z. -/
noncomputable def besselBoundsHalfOffset (positive : Bool) : ℂ :=
  if positive then Real.pi * Complex.I else -(Real.pi * Complex.I)

noncomputable def besselBoundsHalfState (positive : Bool) (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log z + besselBoundsHalfOffset positive) / 2) *
    besselK1CanonicalLogLift (Complex.log z + besselBoundsHalfOffset positive)

noncomputable def besselBoundsHalfSign (positive : Bool) : ℂ :=
  if positive then -Complex.I else Complex.I

theorem bessel_bounds_backward_half_jump (w : ℂ) :
    besselK1CanonicalLogLift (w - Real.pi * Complex.I) =
      -besselK1CanonicalLogLift w + (Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  have h := bessel_K1_canonical_half_jump (w - Real.pi * Complex.I)
  have he : Complex.exp (w - Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [sub_add_cancel, he, bessel_second_I1_odd] at h
  linear_combination h

theorem bessel_bounds_half_state_identity (positive : Bool) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    besselBoundsHalfState positive z =
      besselBoundsHalfSign positive * besselBoundsState true z +
        (Real.pi : ℂ) * besselBoundsState false z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hplus : Complex.exp ((Complex.log z + Real.pi * Complex.I) / 2) =
      besselSecondSqrt z * Complex.I := by
    rw [add_div, show ((Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    rfl
  have hminus : Complex.exp ((Complex.log z - Real.pi * Complex.I) / 2) =
      -(besselSecondSqrt z * Complex.I) := by
    rw [sub_div, show ((Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_sub, Complex.exp_pi_div_two_mul_I]
    simp [besselSecondSqrt, div_eq_mul_inv, Complex.inv_I]
  cases positive
  · change Complex.exp ((Complex.log z - Real.pi * Complex.I) / 2) *
        besselK1CanonicalLogLift (Complex.log z - Real.pi * Complex.I) = _
    rw [hminus, bessel_bounds_backward_half_jump, bessel_K1_canonical_lift_principal hz,
      Complex.exp_log hn]
    dsimp [besselBoundsHalfSign, besselBoundsState, besselBoundsRaw]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      _ = Complex.I * (besselSecondSqrt z * besselK1Canonical z) -
          (Real.pi : ℂ) * besselSecondSqrt z * besselI1 z * Complex.I ^ 2 := by ring
      _ = _ := by rw [hI]; ring
  · change Complex.exp ((Complex.log z + Real.pi * Complex.I) / 2) *
        besselK1CanonicalLogLift (Complex.log z + Real.pi * Complex.I) = _
    rw [hplus, bessel_K1_canonical_half_jump, bessel_K1_canonical_lift_principal hz,
      Complex.exp_log hn]
    dsimp [besselBoundsHalfSign, besselBoundsState, besselBoundsRaw]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      _ = -Complex.I * (besselSecondSqrt z * besselK1Canonical z) -
          (Real.pi : ℂ) * besselSecondSqrt z * besselI1 z * Complex.I ^ 2 := by ring
      _ = _ := by rw [hI]; ring

theorem bessel_bounds_half_sign_norm (positive : Bool) :
    ‖besselBoundsHalfSign positive‖ = 1 := by
  cases positive <;> simp [besselBoundsHalfSign]

theorem bessel_bounds_half_hasDerivAt (positive : Bool) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselBoundsHalfState positive)
      (besselBoundsHalfSign positive * deriv (besselBoundsState true) z +
        (Real.pi : ℂ) * deriv (besselBoundsState false) z) z := by
  have h := (((bessel_bounds_state_analytic true z hz).differentiableAt.hasDerivAt).const_mul
    (besselBoundsHalfSign positive)).add
    (((bessel_bounds_state_analytic false z hz).differentiableAt.hasDerivAt).const_mul (Real.pi : ℂ))
  apply h.congr_of_eventuallyEq
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
  exact bessel_bounds_half_state_identity positive hw

noncomputable def besselBoundsHalfConstant (A : ℝ) : ℝ :=
  besselBoundsStripConstant true A + Real.pi * besselBoundsStripConstant false A

theorem bessel_bounds_actual_half_rows (positive : Bool) {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselBoundsHalfState positive z‖ ≤ besselBoundsHalfConstant A ∧
      ‖deriv (besselBoundsHalfState positive) z‖ ≤ besselBoundsHalfConstant A := by
  have hz := bessel_bounds_strip_slit hy
  have hK := bessel_bounds_actual_strip_rows true hy hx
  have hI := bessel_bounds_actual_strip_rows false hy hx
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  constructor
  · rw [bessel_bounds_half_state_identity positive hz]
    calc
      _ ≤ ‖besselBoundsHalfSign positive * besselBoundsState true z‖ +
          ‖(Real.pi : ℂ) * besselBoundsState false z‖ := norm_add_le _ _
      _ = ‖besselBoundsState true z‖ + Real.pi * ‖besselBoundsState false z‖ := by
        rw [norm_mul, norm_mul, bessel_bounds_half_sign_norm, one_mul, hpi]
      _ ≤ besselBoundsHalfConstant A := add_le_add hK.1
        (mul_le_mul_of_nonneg_left hI.1 Real.pi_pos.le)
  · rw [(bessel_bounds_half_hasDerivAt positive hz).deriv]
    calc
      _ ≤ ‖besselBoundsHalfSign positive * deriv (besselBoundsState true) z‖ +
          ‖(Real.pi : ℂ) * deriv (besselBoundsState false) z‖ := norm_add_le _ _
      _ = ‖deriv (besselBoundsState true) z‖ + Real.pi * ‖deriv (besselBoundsState false) z‖ := by
        rw [norm_mul, norm_mul, bessel_bounds_half_sign_norm, one_mul, hpi]
      _ ≤ besselBoundsHalfConstant A := add_le_add hK.2
        (mul_le_mul_of_nonneg_left hI.2 Real.pi_pos.le)

end RWZ
