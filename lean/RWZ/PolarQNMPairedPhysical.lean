import RWZ.PolarQNMPairedConjugate

namespace RWZ.PolarQNMPaired
open Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem actual_opposite_k_residue (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun k : ℂ=>(k-Complex.I*conj (sPole ell hell n))*
      ContinuedUP.green .polar ell hell (-1) (-Complex.I*k) X Y)
      (𝓝[≠] (Complex.I*conj (sPole ell hell n)))
      (𝓝 (Complex.I*conj (QNMParityTransfer.zResidue ell hell n X Y))) :=
  horizon_residue_s_to_k (fun s=>ContinuedUP.green .polar ell hell (-1) s X Y)
    (conj (sPole ell hell n)) _ (actual_opposite_residue ell hell n hf X Y)

theorem actual_opposite_meromorphic (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell (-1) s X Y) (conj (sPole ell hell n)) := by
  have hb : conj (sPole ell hell n) ∈ ExteriorJost.rayDampingDomain (-1) := by
    simpa [ExteriorJost.rayDampingDomain,ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using neg_pos.mpr hf.plus_bank
  have hn := (PhysicalIncidence.H_rows_strict_analytic .polar ell hell (min X Y) (-1) hb).1.mul
    (ContinuedUP.value_strict_analytic .polar ell hell (Or.inr rfl) (max X Y) _ hb)
  have hw := PhysicalIncidence.fullW_strict_analytic .polar ell hell (Or.inr rfl) _ hb
  exact hn.meromorphicAt.div hw.meromorphicAt

theorem actual_clockwise_pair_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y T : ℝ) :
    pairedMode ell hell n X Y T=
      (-Complex.I)*Complex.exp (-Complex.I*kPole ell hell n*(T:ℂ))*(Complex.I*QNMParityTransfer.zResidue ell hell n X Y)+
      (-Complex.I)*Complex.exp (-Complex.I*(Complex.I*conj (sPole ell hell n))*(T:ℂ))*
        (Complex.I*conj (QNMParityTransfer.zResidue ell hell n X Y)) := by
  rw [actual_time_pair]
  simp only [kPole,PhysicalQNMPaired.clockwise_s_weight]

structure ActualPolarPairFacts (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) : Prop where
  plus_roots : QNMParityTransfer.ZRootFacts ell hell n
  minus_incidence_zero : PhysicalIncidence.Ainc .polar ell hell (-1) (conj (sPole ell hell n))=0
  minus_incidence_simple : deriv (PhysicalIncidence.Ainc .polar ell hell (-1)) (conj (sPole ell hell n))≠0
  minus_W_zero : ContinuedUP.fullW .polar ell hell (-1) (conj (sPole ell hell n))=0
  minus_W_simple : deriv (ContinuedUP.fullW .polar ell hell (-1)) (conj (sPole ell hell n))≠0
  plus_meromorphic : MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell 1 s X Y) (sPole ell hell n)
  minus_meromorphic : MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell (-1) s X Y) (conj (sPole ell hell n))
  plus_s_residue : Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .polar ell hell 1 s X Y)
    (𝓝[≠] (sPole ell hell n)) (𝓝 (QNMParityTransfer.zResidue ell hell n X Y))
  minus_s_residue : Tendsto (fun s : ℂ=>(s-conj (sPole ell hell n))*ContinuedUP.green .polar ell hell (-1) s X Y)
    (𝓝[≠] (conj (sPole ell hell n))) (𝓝 (conj (QNMParityTransfer.zResidue ell hell n X Y)))
  plus_k_residue : Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .polar ell hell 1 (-Complex.I*k) X Y)
    (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*QNMParityTransfer.zResidue ell hell n X Y))
  minus_k_residue : Tendsto (fun k : ℂ=>(k-Complex.I*conj (sPole ell hell n))*ContinuedUP.green .polar ell hell (-1) (-Complex.I*k) X Y)
    (𝓝[≠] (Complex.I*conj (sPole ell hell n))) (𝓝 (Complex.I*conj (QNMParityTransfer.zResidue ell hell n X Y)))
  plus_source : ∀ᶠs : ℂ in 𝓝[≠] (sPole ell hell n),
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Ici Y) Y-
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Iic Y) Y=1
  minus_source : ∀ᶠs : ℂ in 𝓝[≠] (conj (sPole ell hell n)),
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell (-1) s Z Y) (Ici Y) Y-
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell (-1) s Z Y) (Iic Y) Y=1

theorem actual_pair_facts (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) : ActualPolarPairFacts ell hell n X Y := by
  have hm := actual_opposite_simple_zero ell hell n hf
  have hw := actual_opposite_fullW_simple_zero ell hell n hf
  exact ⟨QNMParityTransfer.selected_z_root_facts ell hell n hf,hm.1,hm.2,hw.1,hw.2,
    QNMParityTransfer.selected_z_meromorphic ell hell n hf X Y,actual_opposite_meromorphic ell hell n hf X Y,
    QNMParityTransfer.selected_z_s_residue ell hell n hf X Y,actual_opposite_residue ell hell n hf X Y,
    QNMParityTransfer.selected_z_k_residue ell hell n hf X Y,actual_opposite_k_residue ell hell n hf X Y,
    QNMParityTransfer.selected_z_source ell hell n hf Y,actual_opposite_source ell hell n hf Y⟩

theorem actual_physical_tail (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →∀j : ℕ,ActualPolarPairFacts ell hell (N+j) X Y := by
  obtain ⟨N0,C,_hC,hroot⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun N hN j=>actual_pair_facts ell hell (N+j) (hroot (N+j) (by omega)) X Y⟩

end RWZ.PolarQNMPaired
