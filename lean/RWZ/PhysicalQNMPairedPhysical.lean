import RWZ.PhysicalQNMPairedPhase

namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem actual_opposite_k_residue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*conj (sPole ell hell n))*
      ContinuedUP.green .axial ell hell (-1) (-Complex.I*k) X Y)
      (𝓝[≠] (Complex.I*conj (sPole ell hell n)))
      (𝓝 (Complex.I*conj (residueValue ell hell n X Y))) :=
  horizon_residue_s_to_k (fun s => ContinuedUP.green .axial ell hell (-1) s X Y)
    (conj (sPole ell hell n)) _ (actual_opposite_residue ell hell n hf X Y)

theorem clockwise_s_weight (s r : ℂ) (T : ℝ) :
    (-Complex.I)*Complex.exp (-Complex.I*(Complex.I*s)*(T:ℂ))*(Complex.I*r) =
      Complex.exp (s*(T:ℂ))*r := by
  have he : -Complex.I*(Complex.I*s)*(T:ℂ) = s*(T:ℂ) := by simp [←mul_assoc]
  rw [he]
  linear_combination (-Complex.exp (s*(T:ℂ))*r)*Complex.I_mul_I

theorem actual_clockwise_pair_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y T : ℝ) :
    pairedMode ell hell n X Y T =
      (-Complex.I)*Complex.exp (-Complex.I*kPole ell hell n*(T:ℂ))*(Complex.I*residueValue ell hell n X Y)+
      (-Complex.I)*Complex.exp (-Complex.I*(Complex.I*conj (sPole ell hell n))*(T:ℂ))*
        (Complex.I*conj (residueValue ell hell n X Y)) := by
  rw [actual_time_pair]
  simp only [kPole,clockwise_s_weight]

structure ActualPairFacts (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y : ℝ) : Prop where
  plus_incidence_zero : PhysicalIncidence.Ainc .axial ell hell 1 (sPole ell hell n) = 0
  plus_incidence_simple : deriv (PhysicalIncidence.Ainc .axial ell hell 1) (sPole ell hell n) ≠ 0
  minus_incidence_zero : PhysicalIncidence.Ainc .axial ell hell (-1) (conj (sPole ell hell n)) = 0
  minus_incidence_simple : deriv (PhysicalIncidence.Ainc .axial ell hell (-1)) (conj (sPole ell hell n)) ≠ 0
  plus_s_residue : Tendsto
    (fun s : ℂ => (s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
    (𝓝[≠] (sPole ell hell n)) (𝓝 (residueValue ell hell n X Y))
  minus_s_residue : Tendsto
    (fun s : ℂ => (s-conj (sPole ell hell n))*ContinuedUP.green .axial ell hell (-1) s X Y)
    (𝓝[≠] (conj (sPole ell hell n))) (𝓝 (conj (residueValue ell hell n X Y)))
  plus_k_residue : Tendsto
    (fun k : ℂ => (k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-Complex.I*k) X Y)
    (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*residueValue ell hell n X Y))
  minus_k_residue : Tendsto
    (fun k : ℂ => (k-Complex.I*conj (sPole ell hell n))*ContinuedUP.green .axial ell hell (-1) (-Complex.I*k) X Y)
    (𝓝[≠] (Complex.I*conj (sPole ell hell n))) (𝓝 (Complex.I*conj (residueValue ell hell n X Y)))

theorem actual_pair_facts (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) : ActualPairFacts ell hell n X Y := by
  have hm := actual_opposite_simple_zero ell hell n hf
  refine ⟨hf.incidence_zero,hf.incidence_simple,hm.1,hm.2,
    selected_green_s_residue ell hell n hf X Y,actual_opposite_residue ell hell n hf X Y,?_,
    actual_opposite_k_residue ell hell n hf X Y⟩
  convert selected_green_k_residue ell hell n hf X Y using 1
  dsimp [residueValue]
  ring

/-- An automatic tail cutoff ensures EVERY term is a pair of proved
physical simple QNM poles; no low default root is relabeled physical. -/
theorem actual_physical_tail (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ j : ℕ, ActualPairFacts ell hell (N+j) X Y := by
  obtain ⟨N0,C,_hC,hb⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨N0,?_⟩
  intro N hN j
  exact actual_pair_facts ell hell (N+j) (hb (N+j) (by omega)) X Y

end RWZ.PhysicalQNMPaired
