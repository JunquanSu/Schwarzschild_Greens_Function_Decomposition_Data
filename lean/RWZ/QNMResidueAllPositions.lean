import RWZ.QNMResidueAllPositionsPhase

/-! ACTUAL RW source-normalized residues at every sufficiently high
selected simple pole, ALL finite nonzero fixed spatial positions. Exact
source identities include X=0, but NO asymptotic rate at X=0 is asserted.
No endpoint/equality, paired lower bound, polar or enumeration conclusion. -/
namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def hattedResidue (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) : ℂ :=
  (H ell hell (realCenter n) X (sPole ell hell n)).1*
  (H ell hell (realCenter n) Y (sPole ell hell n)).1/
    (-2*sPole ell hell n*hatB ell hell (realCenter n) (sPole ell hell n)*
      deriv (centeredFamily ell hell n) (sPole ell hell n))

/-- Unconditional exact physical residue dictionary. Bhat!=0 is DERIVED,
not an input. The numerator is the actual propagated Hhat in both positions;
the actual source quotient and physical simple-zero theorem give the limit. -/
theorem actual_hatted_residue_ready (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      hatB ell hell (realCenter n) (sPole ell hell n)≠0 ∧
      ∀X Y : ℝ,
        residueValue ell hell n X Y=hattedResidue ell hell n X Y ∧
        Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .axial ell hell 1 s X Y)
          (𝓝[≠] (sPole ell hell n)) (𝓝 (hattedResidue ell hell n X Y)) ∧
        Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .axial ell hell 1 (-Complex.I*k) X Y)
          (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*hattedResidue ell hell n X Y)) := by
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rb,_hRb,hB⟩ := actual_hatB_safe ell hell width_pos
  obtain ⟨Nc,hcut⟩ := index_cutoff ell Rb 1
  refine ⟨max Nr Nc,?_⟩
  intro n hn
  have hf := hroot n ((le_max_left _ _).trans hn)
  have hRc := (hcut n ((le_max_right _ _).trans hn)).1
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
  have hb := ((hB (realCenter n) hRc).2 _ hs).2.1
  refine ⟨hb,?_⟩
  intro X Y
  have hd : residueValue ell hell n X Y=hattedResidue ell hell n X Y :=
    selected_residue_dictionary ell hell n hf hb X Y
  refine ⟨hd,?_,?_⟩
  · rw [←hd]
    exact selected_green_s_residue ell hell n hf X Y
  · rw [←hd]
    convert selected_green_k_residue ell hell n hf X Y using 1
    unfold residueValue
    ring

/-- Signed negative-negative geometry, with every leading input printed. -/
theorem actual_negative_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X<0) (hY : Y<0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-
        1/(3*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ))‖≤
        C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_residue_rate ell hell hX.ne hY.ne
  refine ⟨N0,C,hC,?_⟩
  intro n hn
  simpa only [leading_negative n hX hY] using hb n hn

/-- Crossed geometry. Its leading phase is -i and has NO parity factor. -/
theorem actual_cross_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : X<0) (hY : 0<Y) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-(-Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)))‖≤
        C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_residue_rate ell hell hX.ne hY.ne'
  refine ⟨N0,C,hC,?_⟩
  intro n hn
  simpa only [leading_cross n hX hY] using hb n hn

theorem normalized_residue_reciprocal (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) :
    normalizedResidue ell hell n X Y=normalizedResidue ell hell n Y X := by
  unfold normalizedResidue residueValue
  rw [add_comm |X| |Y|]
  ring

theorem actual_cross_reverse_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : 0<X) (hY : Y<0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-(-Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)))‖≤
        C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_cross_residue_rate ell hell hY hX
  exact ⟨N0,C,hC,fun n hn=>by rw [normalized_residue_reciprocal];exact hb n hn⟩

theorem actual_positive_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ}
    (hX : 0<X) (hY : 0<Y) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-
        1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ))‖≤
        C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_residue_rate ell hell hX.ne' hY.ne'
  refine ⟨N0,C,hC,?_⟩
  intro n hn
  simpa only [leading_positive n hX hY] using hb n hn

/-- Literal n^(-3/2), with the same explicit leading coefficient. -/
theorem actual_index_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-leading n X Y‖≤C/((n:ℝ)*sqrt (n:ℝ)) := by
  obtain ⟨N0,C,hC,hb⟩ := actual_residue_rate ell hell hX hY
  refine ⟨max N0 1,4*C,by positivity,?_⟩
  intro n hn
  have hN := (le_max_left _ _).trans hn
  have h1 := (le_max_right _ _).trans hn
  have he := mul_le_mul_of_nonneg_left (realCenter_index_rate n h1) hC.le
  calc
    _ ≤ C/(realCenter n*sqrt (realCenter n)) := hb n hN
    _ = C*(1/(realCenter n*sqrt (realCenter n))) := by ring
    _ ≤ C*(4/((n:ℝ)*sqrt (n:ℝ))) := he
    _ = _ := by ring

end RWZ.QNMResidueAllPositions
