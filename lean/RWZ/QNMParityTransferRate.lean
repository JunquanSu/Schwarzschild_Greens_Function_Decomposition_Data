import RWZ.QNMParityTransferCoefficients

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def normalizedZResidue (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) : ℂ :=
  Complex.exp (sPole ell hell n*(((|X|+|Y|):ℝ):ℂ))*zResidue ell hell n X Y

theorem rw_normalized_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) :
    QNMResidueAllPositions.normalizedResidue ell hell n X Y=
      -excitation ell hell (sPole ell hell n)*(poleState .axial ell hell n X).1*(poleState .axial ell hell n Y).1 := by
  simp only [QNMResidueAllPositions.normalizedResidue,residueValue,poleState,
    Prod.smul_fst,Prod.fst,smul_eq_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem z_normalized_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) :
    normalizedZResidue ell hell n X Y=
      -zExcitation ell hell (sPole ell hell n)*(poleState .polar ell hell n X).1*(poleState .polar ell hell n Y).1 := by
  simp only [normalizedZResidue,zResidue,poleState,
    Prod.smul_fst,Prod.fst,smul_eq_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- Strong ACTUAL residue parity error. Its R^-2 remainder is smaller than
R^-3/2 and therefore preserves any separately established physical half
correction. No first-correction or paired-lower-bound premise is used. -/
theorem actual_residue_parity_error (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedZResidue ell hell n X Y+spatialSign X*spatialSign Y*
        QNMResidueAllPositions.normalizedResidue ell hell n X Y‖≤C/(realCenter n)^2 := by
  obtain ⟨Nx,CX,MX,hCX,hMX,hx⟩ := actual_root_state_parity ell hell hX
  obtain ⟨Ny,CY,MY,hCY,hMY,hy⟩ := actual_root_state_parity ell hell hY
  obtain ⟨Ne,CE,hCE,hE⟩ := actual_excitation_bound ell hell
  obtain ⟨Nq,CQ,hCQ,hq⟩ := actual_reflection_factor_ready ell hell
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let D := MX+MY
  let K := CX*(D+CY)+D*CY
  let M := (D+CX)*(D+CY)
  let C := CE*(CQ*M+K)
  have hD : 0<D := by dsimp [D]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨max Nx (max Ny (max Ne (max Nq (max Nr Nc)))),C,by dsimp [C]; positivity,?_⟩
  intro n hn
  have hnx : Nx≤n := (le_max_left _ _).trans hn
  have hny : Ny≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hne : Ne≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnq : Nq≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hnr : Nr≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hnc : Nc≤n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))))
  have hf := hroot n hnr
  obtain ⟨hux,hdx⟩ := hx n hnx
  obtain ⟨huy,hdy⟩ := hy n hny
  have hr1 := (hcut n hnc).2.2.1
  have hrp := realCenter_pos n
  let ux := (poleState .axial ell hell n X).1
  let uy := (poleState .axial ell hell n Y).1
  let zx := (poleState .polar ell hell n X).1
  let zy := (poleState .polar ell hell n Y).1
  let w := spatialSign X*spatialSign Y
  have hex : ‖zx-spatialSign X*ux‖≤CX*(1/realCenter n) := by
    simpa only [zx,ux,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,div_eq_mul_inv,one_mul] using
      (norm_fst_le (poleState .polar ell hell n X-spatialSign X • poleState .axial ell hell n X)).trans hdx
  have hey : ‖zy-spatialSign Y*uy‖≤CY*(1/realCenter n) := by
    simpa only [zy,uy,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,div_eq_mul_inv,one_mul] using
      (norm_fst_le (poleState .polar ell hell n Y-spatialSign Y • poleState .axial ell hell n Y)).trans hdy
  have ha : ‖spatialSign X*ux‖≤D := by
    rw [norm_mul,spatialSign_norm,one_mul]
    exact ((norm_fst_le _).trans hux).trans (by dsimp [D]; linarith)
  have hb : ‖spatialSign Y*uy‖≤D := by
    rw [norm_mul,spatialSign_norm,one_mul]
    exact ((norm_fst_le _).trans huy).trans (by dsimp [D]; linarith)
  have hp := QNMResidueAllPositions.product_error (by positivity : 0≤1/realCenter n)
    ((div_le_one hrp).mpr hr1) hex hey hCX.le hCY.le hD.le ha hb
  have hp1 : ‖zx*zy-w*(ux*uy)‖≤K/realCenter n := by
    have he : (spatialSign X*ux)*(spatialSign Y*uy)=w*(ux*uy) := by dsimp [w]; ring
    simpa only [he,div_eq_mul_inv,one_mul] using hp.1
  have heq : normalizedZResidue ell hell n X Y+w*QNMResidueAllPositions.normalizedResidue ell hell n X Y=
      -excitation ell hell (sPole ell hell n)*
        ((reflectionFactor ell (sPole ell hell n)+1)*(zx*zy)-(zx*zy-w*(ux*uy))) := by
    rw [z_normalized_dictionary,rw_normalized_dictionary,selected_z_excitation ell hell n hf]
    dsimp [zx,zy,ux,uy]
    ring
  change ‖normalizedZResidue ell hell n X Y+w*QNMResidueAllPositions.normalizedResidue ell hell n X Y‖≤_
  rw [heq,norm_mul,norm_neg]
  calc
    _ ≤ ‖excitation ell hell (sPole ell hell n)‖*
      (‖reflectionFactor ell (sPole ell hell n)+1‖*‖zx*zy‖+‖zx*zy-w*(ux*uy)‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_mul] using norm_sub_le ((reflectionFactor ell (sPole ell hell n)+1)*(zx*zy)) (zx*zy-w*(ux*uy))
    _ ≤ (CE/realCenter n)*((CQ/realCenter n)*M+K/realCenter n) := mul_le_mul
      (hE n hne) (add_le_add (mul_le_mul (hq n hnq) hp.2 (norm_nonneg _) (by positivity)) hp1)
      (by positivity) (by positivity)
    _ = _ := by dsimp [C]; ring

end RWZ.QNMParityTransfer
