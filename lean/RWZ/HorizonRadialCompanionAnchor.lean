import RWZ.HorizonRadialCompanionState

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

noncomputable def realCoordinate (q : ℝ) : ℝ := 1+q+Real.log q

theorem actual_real_coordinate {q : ℝ} (hq : 0<q) :
    coordinate Complex.log (q:ℂ)=(realCoordinate q:ℂ) := by
  unfold coordinate realCoordinate
  rw [←Complex.ofReal_log hq.le]
  push_cast
  rfl

theorem real_coordinate_negative {q : ℝ} (hq : 0<q) (hr : q<radius) : realCoordinate q<0 := by
  have hn : ‖(q:ℂ)‖<radius := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hr
  have he := Complex.exp_log (Complex.ofReal_ne_zero.mpr hq.ne')
  have hh := coordinate_real_negative hn he
  rw [actual_real_coordinate hq] at hh
  exact hh

/-- The actual canonical horizon companion, at ALL positive lattice
parameters and without a potential-mass cutoff, equals the true radial
column in both value and ordinary X-derivative row. -/
theorem actual_canonical_radial_rows (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    {q : ℝ} (hq : 0<q) (hr : q<radius) :
    canonicalHorizon (horizonArcExpansion .axial ell hell) ((N:ℂ)/2) (realCoordinate q)=
      value (multipoleL ell) ((N:ℂ)/2) Complex.log (q:ℂ) ∧
    deriv (canonicalHorizon (horizonArcExpansion .axial ell hell) ((N:ℂ)/2)) (realCoordinate q)=
      first (multipoleL ell) ((N:ℂ)/2) Complex.log (q:ℂ) := by
  have hs := positive_lattice_nonresonant hN
  have hX := real_coordinate_negative hq hr
  have hv := horizon_arc_physical_series .axial ell hell ((N:ℂ)/2) hs (realCoordinate q) hX
  have hf := horizon_floquet_canonical_derivative .axial ell hell ((N:ℂ)/2) hs (realCoordinate q) hX
  have hw : (horizonArcExpansion .axial ell hell).w=physicalRWCoeff (multipoleL ell) := rfl
  rw [hw] at hv hf
  have he := Complex.exp_log (Complex.ofReal_ne_zero.mpr hq.ne')
  have hv' := actual_series_value (multipoleL ell) ((N:ℂ)/2) he
  have hf' := actual_series_first (multipoleL ell) ((N:ℂ)/2) he
  rw [actual_real_coordinate hq] at hv' hf'
  exact ⟨hv.trans hv'.symm,hf.trans hf'.symm⟩

end RWZ.HorizonRadialCompanion
