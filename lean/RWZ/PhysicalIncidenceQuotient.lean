import RWZ.PhysicalIncidence

namespace RWZ.PhysicalIncidence
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem full_quotient_dictionary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : s ≠ 0) (X Y : ℝ) :
    ContinuedUP.green p ell hell σ s X Y =
      (ContinuedUP.incoming p ell hell s).value (min X Y)*
        ContinuedUP.value p ell σ s (max X Y)/(Ainc p ell hell σ s*(-2*s)) := by
  rw [ContinuedUP.green_quotient,fullW_eq_incidence p ell hell σ hs]

/-- Complete actual full/direct/coefficient-reflected dictionary for
arbitrary real source positions. Ainc!=0 is EXPLICIT in a lower bank. -/
theorem full_split_dictionary (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (hA : Ainc p ell hell σ s ≠ 0) (X Y : ℝ) :
    ContinuedUP.green p ell hell σ s X Y =
      ContinuedUP.value p ell (-σ) (-s) (min X Y)*ContinuedUP.value p ell σ s (max X Y)/(-2*s)+
      (Aref p ell hell σ s/Ainc p ell hell σ s)*
        ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y/(-2*s) := by
  rw [full_quotient_dictionary p ell hell σ hs X Y,(connection_rows p ell hell hσ hs hd (min X Y)).1]
  rcases le_total X Y with h|h
  · rw [min_eq_left h,max_eq_right h]
    field_simp [hs,hA]
    ring
  · rw [min_eq_right h,max_eq_left h]
    field_simp [hs,hA]
    ring

/-- Actual physical UHP dictionary: no mass cutoff and no incidence
nonvanishing supplied as a caller premise. -/
theorem UHP_full_split (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) (X Y : ℝ) :
    upperPhysicalKernel p ell hell s hs X Y =
      ContinuedUP.value p ell (-σ) (-s) (min X Y)*ContinuedUP.value p ell σ s (max X Y)/(-2*s)+
      (Aref p ell hell σ s/Ainc p ell hell σ s)*
        ContinuedUP.value p ell σ s X*ContinuedUP.value p ell σ s Y/(-2*s) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  rw [←ContinuedUP.green_UHP_eq p ell hell hσ hs hd X Y]
  exact full_split_dictionary p ell hell hσ hs0 hd
    (Ainc_closed_nonzero p ell hell hσ hs.le hs0 hd) X Y

theorem fullW_nonzero_of_Ainc_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : s ≠ 0) (hA : Ainc p ell hell σ s ≠ 0) :
    ContinuedUP.fullW p ell hell σ s ≠ 0 := by
  rw [fullW_eq_incidence p ell hell σ hs]
  exact mul_ne_zero hA (mul_ne_zero (by norm_num) hs)

theorem source_from_incidence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : s ≠ 0) (hA : Ainc p ell hell σ s ≠ 0) (Y : ℝ) :
    derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Ici Y) Y-
      derivWithin (fun X => ContinuedUP.green p ell hell σ s X Y) (Iic Y) Y = 1 :=
  ContinuedUP.green_source_jump p ell hell σ s
    (fullW_nonzero_of_Ainc_nonzero p ell hell σ hs hA) Y

end RWZ.PhysicalIncidence

#print axioms RWZ.PhysicalIncidence.full_split_dictionary
#print axioms RWZ.PhysicalIncidence.UHP_full_split
#print axioms RWZ.PhysicalIncidence.source_from_incidence
