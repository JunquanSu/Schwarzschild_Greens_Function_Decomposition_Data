import RWZ.HorizonArcSeries
import RWZ.PhysicalHorizonDisk

namespace RWZ
open Real Filter Set Metric
open scoped Topology

noncomputable def horizonArcExpansion (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) : PhysicalHorizonExpansion :=
  match p with
  | .axial => physicalRWExpansion (multipoleL ell)
  | .polar => physicalZerilliExpansion ((multipoleL ell-2)/2)
      (by have h := multipole_L_bound ell hell; linarith)

noncomputable def horizonArcPotentialSeries (p : Parity) (ell : ℕ) : ℂ → ℂ :=
  match p with
  | .axial => physicalComplexRW (multipoleL ell)
  | .polar => physicalComplexZerilli ((multipoleL ell-2)/2)

theorem horizon_arc_input_analytic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (horizonArcPotentialSeries p ell) (ball 0 1) := by
  cases p with
  | axial => exact physical_complex_rw_analytic _
  | polar =>
    apply physical_complex_zerilli_analytic
    have h := multipole_L_bound ell hell
    linarith

theorem horizon_arc_input_coefficients (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (horizonArcExpansion p ell hell).w = physicalTaylorCoeff (horizonArcPotentialSeries p ell) := by
  cases p <;> rfl

/-- Actual physical Taylor inputs discharge every primitive coefficient
premise, with a geometric rate whose disk contains this arbitrary X<0. -/
theorem horizon_arc_physical_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : X < 0) :
    ∃ C R : ℝ, ∃ b : ℕ, 0 < C ∧ 0 < R ∧ R*exp X < 1 ∧
      C ≤ (1/4:ℝ)*((b:ℝ)+1) ∧
      (∀ m, ‖(horizonArcExpansion p ell hell).w m‖ ≤ C*R^m) ∧
      ∀ j : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius j →
        ∀ m, ‖physicalFrobeniusCoeff (horizonArcExpansion p ell hell).w s m‖ ≤
          R^m*((m+b).choose b:ℝ) := by
  have hz : ‖-Complex.exp (X:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using exp_lt_one_iff.mpr hX
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := physical_taylor_evaluation_majorant
    (horizon_arc_input_analytic p ell hell) hz
  obtain ⟨b,hb⟩ := exists_nat_ge (4*C)
  have hdegree : C ≤ (1/4:ℝ)*((b:ℝ)+1) := by linarith
  have hw' : ∀ m, ‖(horizonArcExpansion p ell hell).w m‖ ≤ C*R^m := by
    simpa only [horizon_arc_input_coefficients] using hw
  refine ⟨C,R,b,hC,hR,?_,hdegree,hw',?_⟩
  · simpa [Complex.norm_exp] using hdom
  · intro j s hs
    exact horizon_arc_circle_majorant _ hC.le hR hw' b hdegree j s hs

/-- Global canonical identification with the ACTUAL convergent Frobenius
series throughout X<0, for any nonresonant parameter, not just Re(s)>0.
The physical Taylor disk supplies the enlarged patch around the fixed anchor. -/
theorem horizon_arc_canonical_series (d : PhysicalHorizonExpansion) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hcoeff : d.w = physicalTaylorCoeff f)
    (s : ℂ) (hs : HorizonNonresonant s) (X : ℝ) (hX : X < 0) :
    canonicalHorizon d s X = physicalFrobeniusHorizon d.w s X := by
  let a := horizonExpansionAnchor d
  have ha0 : a < 0 := by
    have hh : horizonExpansionEnd d ≤ 0 := min_le_left _ _
    dsimp [a,horizonExpansionAnchor]
    linarith
  obtain ⟨M,hM,hM0⟩ := exists_between (max_lt ha0 hX)
  have haM : a < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hXM : X < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hz : ‖-Complex.exp (M:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using exp_lt_one_iff.mpr hM0
  obtain ⟨C,R,hC,hR,hw,hdom⟩ := physical_taylor_evaluation_majorant hf hz
  have hw' : ∀ j, ‖d.w j‖ ≤ C*R^j := by simpa only [hcoeff] using hw
  have he := continued_horizon_eq_patch d.continuous d.w a M haM s d.zero hs hC hR hw'
    (fun Y hY => by
      have hRexp : R*exp M < 1 := by simpa [Complex.norm_exp] using hdom
      exact (mul_lt_mul_of_pos_left (exp_lt_exp.mpr hY) hR).trans hRexp)
    (fun Y hY => d.source Y (hY.trans hM0)) hXM
  exact he

theorem horizon_arc_physical_series (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : HorizonNonresonant s) (X : ℝ) (hX : X < 0) :
    canonicalHorizon (horizonArcExpansion p ell hell) s X =
      physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w s X :=
  horizon_arc_canonical_series _ _ (horizon_arc_input_analytic p ell hell)
    (horizon_arc_input_coefficients p ell hell) s hs X hX

end RWZ
