import RWZ.QNMPairedSurvivorActual

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- ACTUAL half-order paired survivor at every strict earlier phase zero.
No desired lower bound, matching estimate, residue or root is a premise. -/
theorem actual_exceptional_scaled_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|)
    (hs : Real.sin (height*(T-(|X|+|Y|)))=0) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c/Real.sqrt (realCenter n)≤‖PhysicalQNMPaired.allScaledPair ell hell n X Y T‖ := by
  obtain ⟨Ne,C,hC,he⟩ := actual_scaled_pair_first ell hell hX hY T
  let A := 2*beta ell*PhysicalQNMPaired.phaseScale*|imaginaryFactor (negCount X Y) (T-(|X|+|Y|))|
  have hA : 0<A := (firstPairCoefficient_lower ell hell 0 hT hs).1
  obtain ⟨Nc,hcut⟩ := half_order_cutoff ell (C:=C) hA
  refine ⟨max Ne Nc,A/2,half_pos hA,?_⟩
  intro n hn
  have hE := he n ((le_max_left _ _).trans hn)
  have hz := (PhysicalQNMPaired.all_leading_pair_zero_iff n X Y T).mpr hs
  rw [hz,zero_add] at hE
  have hl := half_order_error_lower hA hC.le
    (firstPairCoefficient_lower ell hell n hT hs).2
    (hcut n ((le_max_right _ _).trans hn)).2 hE
  convert hl using 1;ring

/-- Unscaled actual paired terms remain uniformly separated from zero.
The exponential strict-earlier factor dominates the R^(-3/2) survivor. -/
theorem actual_exceptional_term_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|)
    (hs : Real.sin (height*(T-(|X|+|Y|)))=0) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c≤‖PhysicalQNMPaired.pairedMode ell hell n X Y T‖ := by
  obtain ⟨Nl,c,hc,hl⟩ := actual_exceptional_scaled_lower ell hell hX hY hT hs
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let a := |X|+|Y|-T
  have ha : 0<a := by dsimp [a];linarith
  refine ⟨max Nl Nc,c*a^2/4,by positivity,?_⟩
  intro n hn
  have hh := hl n ((le_max_left _ _).trans hn)
  rw [PhysicalQNMPaired.allScaledPair,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (realCenter_pos n),Complex.norm_exp] at hh
  have hre : ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ)).re= -(a*realCenter n) := by dsimp [a];simp;ring
  rw [hre] at hh
  exact strict_early_unscale (hcut n ((le_max_right _ _).trans hn)).2.2.1 ha hh

/-- Polar transfer consumes the ACTUAL O(R^-2) source-residue parity
error. It preserves the already established RW half-order survivor. -/
theorem actual_polar_exceptional_scaled_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|)
    (hs : Real.sin (height*(T-(|X|+|Y|)))=0) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c/Real.sqrt (realCenter n)≤‖PolarQNMPaired.scaledPair ell hell n X Y T‖ := by
  obtain ⟨Nr,c,hc,hr⟩ := actual_exceptional_scaled_lower ell hell hX hY hT hs
  obtain ⟨Np,C,hC,hp⟩ := PolarQNMPaired.actual_scaled_pair_parity_error ell hell hX hY T
  obtain ⟨Nc,hcut⟩ := half_order_cutoff ell (C:=C) hc
  refine ⟨max Nr (max Np Nc),c/2,half_pos hc,?_⟩
  intro n hn
  have hnr := (le_max_left _ _).trans hn
  have hnp := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h := PolarQNMPaired.half_order_stability_instrument
    (PolarQNMPaired.parityWeight_norm X Y) (realCenter_pos n) hc hC.le
    (hcut n hnc).2 (hp n hnp) (hr n hnr)
  convert h using 1;ring

theorem actual_polar_exceptional_term_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|)
    (hs : Real.sin (height*(T-(|X|+|Y|)))=0) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c≤‖PolarQNMPaired.pairedMode ell hell n X Y T‖ := by
  obtain ⟨Nl,c,hc,hl⟩ := actual_polar_exceptional_scaled_lower ell hell hX hY hT hs
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let a := |X|+|Y|-T
  have ha : 0<a := by dsimp [a];linarith
  refine ⟨max Nl Nc,c*a^2/4,by positivity,?_⟩
  intro n hn
  have hh := hl n ((le_max_left _ _).trans hn)
  rw [PolarQNMPaired.scaledPair,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (realCenter_pos n),Complex.norm_exp] at hh
  have hre : ((realCenter n:ℂ)*((T-(|X|+|Y|):ℝ):ℂ)).re= -(a*realCenter n) := by dsimp [a];simp;ring
  rw [hre] at hh
  exact strict_early_unscale (hcut n ((le_max_right _ _).trans hn)).2.2.1 ha hh

end RWZ.QNMPairedSurvivor
