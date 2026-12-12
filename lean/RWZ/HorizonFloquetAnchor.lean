import RWZ.HorizonFloquetRows

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The actual real canonical wave, normalized by the shared parameter s. -/
noncomputable def horizonFloquetCanonicalState (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (X : ℝ) : RadialState :=
  (canonicalHorizon (horizonArcExpansion p ell hell) σ X,
    deriv (canonicalHorizon (horizonArcExpansion p ell hell) σ) X/s)

theorem horizon_floquet_canonical_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℂ) (hσ : HorizonNonresonant σ) (X : ℝ) (hX : X < 0) :
    deriv (canonicalHorizon (horizonArcExpansion p ell hell) σ) X =
      physicalFrobeniusHorizonState (horizonArcExpansion p ell hell).w σ X := by
  have he : canonicalHorizon (horizonArcExpansion p ell hell) σ =ᶠ[𝓝 X]
      (fun Y : ℝ => physicalFrobeniusHorizon (horizonArcExpansion p ell hell).w σ Y) := by
    filter_upwards [eventually_lt_nhds hX] with Y hY
    exact horizon_arc_physical_series p ell hell σ hσ Y hY
  rw [he.deriv_eq]
  exact ((horizon_floquet_physical_system p ell hell σ X hσ (by simpa using hX)).1.comp_ofReal).deriv

/-- All h>0, with no potential-mass cutoff and no assumed canonical value. -/
theorem horizon_floquet_actual_anchor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s σ : ℂ) (hσ : HorizonNonresonant σ) (h : ℝ) (hh : 0 < h) :
    horizonFloquetState p ell hell s σ h 0 = horizonFloquetCanonicalState p ell hell s σ (-h) := by
  have hneg : -h < 0 := by linarith
  simp only [horizonFloquetState,horizonFloquetPath,Complex.ofReal_zero,zero_mul,add_zero,
    horizonFloquetCanonicalState]
  rw [horizon_arc_physical_series p ell hell σ hσ (-h) hneg,
    horizon_floquet_canonical_derivative p ell hell σ hσ (-h) hneg]

/-- Determinant in the (u,u_X/s) state convention. The companion uses s,
not -s; the exact physical Wronskian is -2s. -/
theorem horizon_floquet_canonical_determinant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) (X : ℝ) :
    (horizonFloquetCanonicalState p ell hell s s X).1*
      (horizonFloquetCanonicalState p ell hell s (-s) X).2-
    (horizonFloquetCanonicalState p ell hell s s X).2*
      (horizonFloquetCanonicalState p ell hell s (-s) X).1 = -2 := by
  have hW := horizon_basis_wronskian (horizonArcExpansion p ell hell) s X hs0 hs hms
  have hid : (horizonFloquetCanonicalState p ell hell s s X).1*
      (horizonFloquetCanonicalState p ell hell s (-s) X).2-
    (horizonFloquetCanonicalState p ell hell s s X).2*
      (horizonFloquetCanonicalState p ell hell s (-s) X).1 =
        horizonBasisWronskian (horizonArcExpansion p ell hell) s X/s := by
    unfold horizonFloquetCanonicalState horizonBasisWronskian
    simp only
    ring
  rw [hid,hW]
  field_simp

theorem horizon_floquet_initial_determinant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s))
    (h : ℝ) (hh : 0 < h) :
    (horizonFloquetState p ell hell s s h 0).1*(horizonFloquetState p ell hell s (-s) h 0).2-
      (horizonFloquetState p ell hell s s h 0).2*(horizonFloquetState p ell hell s (-s) h 0).1 = -2 := by
  rw [horizon_floquet_actual_anchor p ell hell s s hs h hh,
    horizon_floquet_actual_anchor p ell hell s (-s) hms h hh]
  exact horizon_floquet_canonical_determinant p ell hell s hs0 hs hms (-h)

end RWZ
