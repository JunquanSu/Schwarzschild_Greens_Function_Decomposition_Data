import RWZ.SpectralContourCompletionQNMMembership

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

theorem selected_sPole_injective (ell : ℕ) (hell : 2≤ell) : Function.Injective (sPole ell hell) := by
  intro n m he
  have hn := abs_le.mp (selected_coordinate_bounds ell hell n).1
  have hm := abs_le.mp (selected_coordinate_bounds ell hell m).1
  have hr := congrArg Complex.re he
  rcases lt_trichotomy n m with hlt|heq|hgt
  · have hcast : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m from hlt)
    unfold realCenter at hn hm
    linarith [radius_clearance]
  · exact heq
  · have hcast : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n from hgt)
    unfold realCenter at hn hm
    linarith [radius_clearance]

theorem selected_kPole_injective (ell : ℕ) (hell : 2≤ell) : Function.Injective (kPole ell hell) := by
  intro n m he
  apply selected_sPole_injective ell hell
  apply mul_left_cancel₀ I_ne_zero
  exact he

theorem selected_conjugate_k_injective (ell : ℕ) (hell : 2≤ell) :
    Function.Injective (fun n=>I*conj (sPole ell hell n)) := by
  intro n m he
  have hs := mul_left_cancel₀ I_ne_zero he
  exact selected_sPole_injective ell hell (by simpa using congrArg conj hs)

theorem selected_pair_distinct (ell : ℕ) (hell : 2≤ell) (n m : ℕ) :
    kPole ell hell n≠I*conj (sPole ell hell m) := by
  intro he
  have hr := congrArg Complex.re he
  rw [(selected_conjugate_frequency ell hell m).1] at hr
  linarith [(selected_frequency_coordinates ell hell n).1,
    (selected_frequency_coordinates ell hell m).1]

/-- All three finite operations refer to actual retained points. The
image has no duplicated indices or opposite-bank identifications. -/
theorem selected_pair_finset_disjoint (ell : ℕ) (hell : 2≤ell) (s : Finset ℕ) :
    Disjoint (s.image (kPole ell hell)) (s.image (fun n=>I*conj (sPole ell hell n))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨n,_hn,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨m,_hm,he⟩ := Finset.mem_image.mp hb
  exact selected_pair_distinct ell hell n m he.symm

end RWZ.SpectralContourCompletion
