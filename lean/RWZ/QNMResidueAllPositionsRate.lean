import RWZ.QNMResidueAllPositionsCauchy

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

noncomputable def normalizedResidue (ell : ℕ) (hell : 2≤ell) (n : ℕ) (X Y : ℝ) : ℂ :=
  Complex.exp (sPole ell hell n*(((|X|+|Y|):ℝ):ℂ))*residueValue ell hell n X Y

theorem normalized_residue_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C)
    (hB : hatB ell hell (realCenter n) (sPole ell hell n)≠0) (X Y : ℝ) :
    normalizedResidue ell hell n X Y= -excitation ell hell (sPole ell hell n)*
      (mode ell hell (realCenter n) (sPole ell hell n) X).1*
      (mode ell hell (realCenter n) (sPole ell hell n) Y).1 := by
  rw [selected_mode_dictionary ell hell n hf hB X,selected_mode_dictionary ell hell n hf hB Y]
  simp only [normalizedResidue,residueValue,Prod.smul_fst,Prod.fst,smul_eq_mul,
    Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- Generic product error with explicit bounded targets, used only after
all actual root/radial premises have been discharged by previous theorems. -/
theorem product_error {x y a b : ℂ} {ε CX CY D : ℝ}
    (he0 : 0≤ε) (he1 : ε≤1) (hx : ‖x-a‖≤CX*ε) (hy : ‖y-b‖≤CY*ε)
    (hCX : 0≤CX) (hCY : 0≤CY) (hD : 0≤D) (ha : ‖a‖≤D) (hb : ‖b‖≤D) :
    ‖x*y-a*b‖≤(CX*(D+CY)+D*CY)*ε ∧ ‖x*y‖≤(D+CX)*(D+CY) := by
  have hxn : ‖x‖≤D+CX := by
    have h := (norm_sub_norm_le x a).trans hx
    nlinarith [mul_le_mul_of_nonneg_left he1 hCX]
  have hyn : ‖y‖≤D+CY := by
    have h := (norm_sub_norm_le y b).trans hy
    nlinarith [mul_le_mul_of_nonneg_left he1 hCY]
  constructor
  · rw [show x*y-a*b=(x-a)*y+a*(y-b) by ring]
    calc
      _ ≤ ‖x-a‖*‖y‖+‖a‖*‖y-b‖ := by simpa only [norm_mul] using norm_add_le ((x-a)*y) (a*(y-b))
      _ ≤ (CX*ε)*(D+CY)+D*(CY*ε) := add_le_add
        (mul_le_mul hx hyn (norm_nonneg _) (by positivity))
        (mul_le_mul ha hy (norm_nonneg _) hD)
      _ = _ := by ring
  · rw [norm_mul]
    exact mul_le_mul hxn hyn (norm_nonneg _) (by positivity)

/-- ACTUAL s-residue at any fixed nonzero finite real X,Y. The leading
coefficient uses the explicit model CENTER, not an unknown perturbed root.
All root, derivative, Bhat and radial bounds are consumed internally. -/
theorem actual_residue_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖normalizedResidue ell hell n X Y-leading n X Y‖≤C/(realCenter n*sqrt (realCenter n)) := by
  obtain ⟨Ne,Ce,hCe,hE⟩ := actual_center_excitation_rate ell hell
  obtain ⟨Nx,CX,hCX,hx⟩ := actual_root_mode_ready ell hell hX
  obtain ⟨Ny,CY,hCY,hy⟩ := actual_root_mode_ready ell hell hY
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Nc,hcut⟩ := index_cutoff ell 1 1
  let F := PhysicalIncidenceN1.muBound (height+2)
  let D := 1+F
  let K := CX*(D+CY)+D*CY
  let M := (D+CX)*(D+CY)
  let C := Ce*M+F*K
  have hF : 0<F := Real.exp_pos _
  have hD : 0<D := by dsimp [D]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨max Ne (max Nx (max Ny (max Nr Nc))),C,by dsimp [C]; positivity,?_⟩
  intro n hn
  have hne : Ne≤n := (le_max_left _ _).trans hn
  have hnx : Nx≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hny : Ny≤n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnr : Nr≤n := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hnc : Nc≤n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hf := hroot n hnr
  obtain ⟨hBx,hex⟩ := hx n hnx
  obtain ⟨_hBy,hey⟩ := hy n hny
  have hR1 := (hcut n hnc).2.2.1
  have hsqrt := PhysicalIncidenceN1.rate_control hR1
  have hpx := (norm_fst_le (mode ell hell (realCenter n) (sPole ell hell n) X-centerTarget n X)).trans hex
  have hpy := (norm_fst_le (mode ell hell (realCenter n) (sPole ell hell n) Y-centerTarget n Y)).trans hey
  have htx := (norm_fst_le (centerTarget n X)).trans (center_target_bound n X)
  have hty := (norm_fst_le (centerTarget n Y)).trans (center_target_bound n Y)
  have hp := product_error (by positivity : 0≤1/sqrt (realCenter n))
    ((div_le_one hsqrt.1).mpr hsqrt.2.1)
    (by simpa only [div_eq_mul_inv,one_mul] using hpx)
    (by simpa only [div_eq_mul_inv,one_mul] using hpy) hCX.le hCY.le hD.le htx hty
  have hc : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      center_disk_contained n _ (mem_closedBall_self radius_pos.le)
  have hl := centerLeading_norm (PhysicalIncidenceN1.mu_norm_bounds hc).2
  rw [normalized_residue_dictionary ell hell n hf hBx X Y]
  simp only [leading,mul_assoc]
  let xy := (mode ell hell (realCenter n) (sPole ell hell n) X).1*
    (mode ell hell (realCenter n) (sPole ell hell n) Y).1
  let ab := (centerTarget n X).1*(centerTarget n Y).1
  change ‖-excitation ell hell (sPole ell hell n)*xy-(-centerLeading n*ab)‖≤_
  rw [show -excitation ell hell (sPole ell hell n)*xy-(-centerLeading n*ab)=
    -((excitation ell hell (sPole ell hell n)-centerLeading n)*xy+centerLeading n*(xy-ab)) by ring,norm_neg]
  calc
    _ ≤ ‖excitation ell hell (sPole ell hell n)-centerLeading n‖*‖xy‖+
      ‖centerLeading n‖*‖xy-ab‖ := by simpa only [norm_mul] using (norm_add_le
        ((excitation ell hell (sPole ell hell n)-centerLeading n)*xy) (centerLeading n*(xy-ab)))
    _ ≤ (Ce/(realCenter n*sqrt (realCenter n)))*M+
      (F/realCenter n)*(K*(1/sqrt (realCenter n))) := add_le_add
      (mul_le_mul (hE n hne) hp.2 (norm_nonneg _) (by positivity))
      (mul_le_mul hl hp.1 (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [C]; ring

end RWZ.QNMResidueAllPositions
