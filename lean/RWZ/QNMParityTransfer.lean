import RWZ.QNMParityTransferCauchy

/-! Actual Z simple QNM zeros, source/meromorphic residues and all fixed
nonzero spatial positions. The stronger parity defect is O(R^-2), derived
from actual finite real-ODE slope and normalized Darboux BOTH-row maps.
No equality, first-critical-coefficient or paired-lower claim is made. -/
namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

structure ZResidueFacts (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y C : ℝ) : Prop where
  roots : ZRootFacts ell hell n
  meromorphic : MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell 1 s X Y) (sPole ell hell n)
  s_residue : Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .polar ell hell 1 s X Y)
    (𝓝[≠] (sPole ell hell n)) (𝓝 (zResidue ell hell n X Y))
  k_residue : Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .polar ell hell 1 (-Complex.I*k) X Y)
    (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*zResidue ell hell n X Y))
  source : ∀ᶠs : ℂ in 𝓝[≠] (sPole ell hell n),
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Ici Y) Y-
    derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Iic Y) Y=1
  leading_error : ‖normalizedZResidue ell hell n X Y-zLeading n X Y‖≤C/(realCenter n*sqrt (realCenter n))
  sharp_parity_error : ‖normalizedZResidue ell hell n X Y+spatialSign X*spatialSign Y*
    QNMResidueAllPositions.normalizedResidue ell hell n X Y‖≤C/(realCenter n)^2

/-- Final unconditional actual Z consumer. All roots/guards/radial/
residue/asymptotic inputs are proved internally, not physical premises. -/
theorem actual_z_all_positions_ready (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n → ZResidueFacts ell hell n X Y C := by
  obtain ⟨Ns,hS⟩ := actual_z_residue_ready ell hell
  obtain ⟨Nl,CL,hCL,hL⟩ := actual_z_residue_rate ell hell hX hY
  obtain ⟨Np,CP,_hCP,hP⟩ := actual_residue_parity_error ell hell hX hY
  refine ⟨max Ns (max Nl Np),max CL CP,lt_of_lt_of_le hCL (le_max_left _ _),?_⟩
  intro n hn
  have hns := (le_max_left _ _).trans hn
  have hnl := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnp := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hr,hd⟩ := hS n hns
  obtain ⟨hm,hs,hk,hsrc⟩ := hd X Y
  have hRp := realCenter_pos n
  exact ⟨hr,hm,hs,hk,hsrc,(hL n hnl).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hP n hnp).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

theorem z_leading_reciprocal (n : ℕ) (X Y : ℝ) : zLeading n X Y=zLeading n Y X := by
  unfold zLeading
  rw [QNMResidueAllPositions.leading_reciprocal n X Y]
  ring

theorem z_leading_cross_reverse (n : ℕ) {X Y : ℝ} (hX : 0<X) (hY : Y<0) :
    zLeading n X Y= -Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)) := by
  rw [z_leading_reciprocal]
  exact z_leading_cross n hY hX

theorem actual_z_index_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedZResidue ell hell n X Y-zLeading n X Y‖≤C/((n:ℝ)*sqrt (n:ℝ)) := by
  obtain ⟨N0,C,hC,hR⟩ := actual_z_residue_rate ell hell hX hY
  refine ⟨max N0 1,4*C,by positivity,?_⟩
  intro n hn
  have h1 := (le_max_right _ _).trans hn
  calc
    _ ≤ C/(realCenter n*sqrt (realCenter n)) := hR n ((le_max_left _ _).trans hn)
    _ = C*(1/(realCenter n*sqrt (realCenter n))) := by ring
    _ ≤ C*(4/((n:ℝ)*sqrt (n:ℝ))) := mul_le_mul_of_nonneg_left (realCenter_index_rate n h1) hC.le
    _ = _ := by ring

end RWZ.QNMParityTransfer
