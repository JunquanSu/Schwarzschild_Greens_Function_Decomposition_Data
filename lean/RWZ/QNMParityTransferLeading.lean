import RWZ.QNMParityTransferFrequency

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def zLeading (n : ℕ) (X Y : ℝ) : ℂ :=
  -(spatialSign X*spatialSign Y)*QNMResidueAllPositions.leading n X Y

/-- Actual polar leading radial rows at every fixed nonzero position.
The sharper O(1/R) signed RW/Z row difference is kept separately above. -/
theorem actual_z_root_rows (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖poleState .polar ell hell n X-spatialSign X • QNMResidueAllPositions.centerTarget n X‖≤C/sqrt (realCenter n) := by
  obtain ⟨Nz,CZ,M,hCZ,_hM,hZ⟩ := actual_root_state_parity ell hell hX
  obtain ⟨Nr,CR,hCR,hR⟩ := QNMResidueAllPositions.actual_root_up_rows ell hell hX
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  refine ⟨max Nz (max Nr Nc),CZ+CR,by positivity,?_⟩
  intro n hn
  have hnz := (le_max_left _ _).trans hn
  have hnr := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hr1 := (hcut n hnc).2.2.1
  have hw := hR n hnr
  change ‖poleState .axial ell hell n X-QNMResidueAllPositions.centerTarget n X‖≤CR/sqrt (realCenter n) at hw
  have hp : CZ/realCenter n≤CZ/sqrt (realCenter n) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (QNMActualRadial.inverse_radius_sqrt hr1) hCZ.le
  calc
    _ ≤ ‖poleState .polar ell hell n X-spatialSign X • poleState .axial ell hell n X‖+
      ‖spatialSign X • poleState .axial ell hell n X-spatialSign X • QNMResidueAllPositions.centerTarget n X‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ CZ/realCenter n+CR/sqrt (realCenter n) := by
      rw [←smul_sub,norm_smul,spatialSign_norm,one_mul]
      exact add_le_add (hZ n hnz).2 hw
    _ ≤ _ := (add_le_add_right hp _).trans_eq (by ring)

/-- Actual polar all-position residue leading rate, with the stronger
R^-2 parity error consumed internally and no desired asymptotic premise. -/
theorem actual_z_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedZResidue ell hell n X Y-zLeading n X Y‖≤C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨Nz,CZ,hCZ,hZ⟩ := actual_residue_parity_error ell hell hX hY
  obtain ⟨Nr,CR,hCR,hR⟩ := QNMResidueAllPositions.actual_residue_rate ell hell hX hY
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  refine ⟨max Nz (max Nr Nc),CZ+CR,by positivity,?_⟩
  intro n hn
  have hnz := (le_max_left _ _).trans hn
  have hnr := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hr1 := (hcut n hnc).2.2.1
  have hnorm : ‖spatialSign X*spatialSign Y‖=1 := by rw [norm_mul,spatialSign_norm,spatialSign_norm,one_mul]
  have hp : CZ/(realCenter n)^2≤CZ/(realCenter n*sqrt (realCenter n)) := by
    calc
      _ = (CZ/realCenter n)*(1/realCenter n) := by ring
      _ ≤ (CZ/realCenter n)*(1/sqrt (realCenter n)) := mul_le_mul_of_nonneg_left
        (QNMActualRadial.inverse_radius_sqrt hr1) (by positivity)
      _ = _ := by ring
  have he : normalizedZResidue ell hell n X Y-zLeading n X Y=
      (normalizedZResidue ell hell n X Y+spatialSign X*spatialSign Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y)-
      (spatialSign X*spatialSign Y)*(QNMResidueAllPositions.normalizedResidue ell hell n X Y-QNMResidueAllPositions.leading n X Y) := by
    unfold zLeading
    ring
  rw [he]
  calc
    _ ≤ ‖normalizedZResidue ell hell n X Y+spatialSign X*spatialSign Y*QNMResidueAllPositions.normalizedResidue ell hell n X Y‖+
      ‖(spatialSign X*spatialSign Y)*(QNMResidueAllPositions.normalizedResidue ell hell n X Y-QNMResidueAllPositions.leading n X Y)‖ := norm_sub_le _ _
    _ ≤ CZ/(realCenter n)^2+CR/(realCenter n*sqrt (realCenter n)) := by
      rw [norm_mul,hnorm,one_mul]
      exact add_le_add (hZ n hnz) (hR n hnr)
    _ ≤ _ := (add_le_add_right hp _).trans_eq (by ring)

theorem z_leading_positive (n : ℕ) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    zLeading n X Y= -1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)) := by
  simp only [zLeading,spatialSign,if_pos hX,if_pos hY,one_mul,neg_one_mul,
    QNMResidueAllPositions.leading_positive n hX hY,neg_div]

theorem z_leading_negative (n : ℕ) {X Y : ℝ} (hX : X<0) (hY : Y<0) :
    zLeading n X Y= -1/(3*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ)) := by
  simp only [zLeading,spatialSign,if_neg (not_lt.mpr hX.le),if_neg (not_lt.mpr hY.le),neg_one_mul,neg_neg,one_mul,
    QNMResidueAllPositions.leading_negative n hX hY,neg_div]

theorem z_leading_cross (n : ℕ) {X Y : ℝ} (hX : X<0) (hY : 0<Y) :
    zLeading n X Y= -Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)) := by
  simp only [zLeading,spatialSign,if_neg (not_lt.mpr hX.le),if_pos hY,mul_one,neg_neg,one_mul,
    QNMResidueAllPositions.leading_cross n hX hY]

end RWZ.QNMParityTransfer
