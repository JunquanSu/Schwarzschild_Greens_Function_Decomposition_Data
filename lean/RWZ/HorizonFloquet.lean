import RWZ.HorizonFloquetPropagation

/-! Actual canonical Floquet eigenvectors. Both states are nonzero and have
determinant -2; P is the existing actual ordered-integral propagator. -/
namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_floquet_canonical_states_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) (X : ℝ) :
    horizonFloquetCanonicalState p ell hell s s X ≠ 0 ∧
      horizonFloquetCanonicalState p ell hell s (-s) X ≠ 0 := by
  have hd := horizon_floquet_canonical_determinant p ell hell s hs0 hs hms X
  constructor <;> intro he <;> rw [he] at hd <;> norm_num at hd

/-- The actual initial columns are independent even before distinguishing
their multipliers. This excludes a vacuous zero-state eigenrelation. -/
theorem horizon_floquet_canonical_independent (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s))
    (X : ℝ) (a b : ℂ)
    (he : a • horizonFloquetCanonicalState p ell hell s s X+
      b • horizonFloquetCanonicalState p ell hell s (-s) X = 0) : a = 0 ∧ b = 0 := by
  let v := horizonFloquetCanonicalState p ell hell s s X
  let w := horizonFloquetCanonicalState p ell hell s (-s) X
  have h1 : a*v.1+b*w.1 = 0 := by simpa [v,w,smul_eq_mul] using congrArg Prod.fst he
  have h2 : a*v.2+b*w.2 = 0 := by simpa [v,w,smul_eq_mul] using congrArg Prod.snd he
  have hd : v.1*w.2-v.2*w.1 = -2 :=
    horizon_floquet_canonical_determinant p ell hell s hs0 hs hms X
  have ha : a*(-2) = 0 := by linear_combination w.2*h1-w.1*h2-a*hd
  have hb : b*(-2) = 0 := by linear_combination v.1*h2-v.2*h1-b*hd
  exact ⟨(mul_eq_zero.mp ha).resolve_right (by norm_num),
    (mul_eq_zero.mp hb).resolve_right (by norm_num)⟩

/-- Fixed-ell RW/Z actual physical theorem. The hypotheses are just the
physical mode/domain and the two explicit nonresonance conditions.
No solution equation, matching or desired operator action is assumed. -/
theorem horizon_floquet_physical_eigenvectors (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s))
    (h : ℝ) (hh : 0 < h) :
    horizonFloquetCanonicalState p ell hell s s (-h) ≠ 0 ∧
    horizonFloquetCanonicalState p ell hell s (-s) (-h) ≠ 0 ∧
    horizonMonodromyOperator p ell h s (horizonFloquetCanonicalState p ell hell s s (-h)) =
      horizonFloquetMultiplier s • horizonFloquetCanonicalState p ell hell s s (-h) ∧
    horizonMonodromyOperator p ell h s (horizonFloquetCanonicalState p ell hell s (-s) (-h)) =
      horizonFloquetMultiplier (-s) • horizonFloquetCanonicalState p ell hell s (-s) (-h) := by
  have hn := horizon_floquet_canonical_states_nonzero p ell hell s hs0 hs hms (-h)
  exact ⟨hn.1,hn.2,horizon_floquet_eigenstate_plus p ell hell s hs0 hs h hh,
    horizon_floquet_eigenstate_minus p ell hell s hs0 hms h hh⟩

/-- Unit canonical normalization, including the companion's minus sign in
the shared-s second row. These are limits of actual real canonical states. -/
theorem horizon_floquet_physical_units (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s)) :
    Tendsto (fun X => (horizonFloquetCanonicalState p ell hell s s X).1/Complex.exp (s*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => (horizonFloquetCanonicalState p ell hell s s X).2/Complex.exp (s*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => (horizonFloquetCanonicalState p ell hell s (-s) X).1/Complex.exp ((-s)*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => (horizonFloquetCanonicalState p ell hell s (-s) X).2/Complex.exp ((-s)*(X:ℂ)))
      atBot (𝓝 (-1)) := by
  have hu := horizon_nonresonant_unit_state (horizonArcExpansion p ell hell) s hs0 hs
  have hm := horizon_nonresonant_unit_state (horizonArcExpansion p ell hell) (-s) (neg_ne_zero.mpr hs0) hms
  refine ⟨hu.1,?_,hm.1,?_⟩
  · convert hu.2 using 1
    funext X
    simp only [horizonFloquetCanonicalState,div_div]
  · convert hm.2.neg using 1
    funext X
    simp only [horizonFloquetCanonicalState,div_div,neg_mul,div_neg,neg_neg]

end RWZ
