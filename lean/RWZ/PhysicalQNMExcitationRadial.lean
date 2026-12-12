import RWZ.PhysicalQNMExcitationCenter
import RWZ.PhysicalQNMExcitationResidue
import RWZ.QNMActualRadial

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology

theorem two_factor_error {x y : ℂ} {ε CX CY : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hx : ‖x-1‖ ≤ CX*ε) (hy : ‖y-1‖ ≤ CY*ε) :
    ‖x*y-1‖ ≤ (CX*(1+CY)+CY)*ε ∧ ‖x*y‖ ≤ (1+CX)*(1+CY) := by
  have hxn : ‖x‖ ≤ 1+CX := by
    have h := (norm_add_le (x-1) 1).trans (add_le_add_right hx ‖(1:ℂ)‖)
    simp only [sub_add_cancel,norm_one] at h
    nlinarith [mul_le_mul_of_nonneg_left hε1 hCX]
  have hyn : ‖y‖ ≤ 1+CY := by
    have h := (norm_add_le (y-1) 1).trans (add_le_add_right hy ‖(1:ℂ)‖)
    simp only [sub_add_cancel,norm_one] at h
    nlinarith [mul_le_mul_of_nonneg_left hε1 hCY]
  constructor
  · rw [show x*y-1=(x-1)*y+(y-1) by ring]
    calc
      _ ≤ ‖x-1‖*‖y‖+‖y-1‖ := by simpa only [norm_mul] using norm_add_le ((x-1)*y) (y-1)
      _ ≤ (CX*ε)*(1+CY)+CY*ε := add_le_add
        (mul_le_mul hx hyn (norm_nonneg _) (by positivity)) hy
      _ = _ := by ring
  · rw [norm_mul]
    exact mul_le_mul hxn hyn (norm_nonneg _) (by positivity)

noncomputable def residueValue (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y : ℝ) : ℂ :=
  -excitation ell hell (sPole ell hell n)*ContinuedUP.value .axial ell 1 (sPole ell hell n) X*
    ContinuedUP.value .axial ell 1 (sPole ell hell n) Y

theorem weighted_residue_dictionary (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) (X Y : ℝ) :
    Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*residueValue ell hell n X Y =
      -excitation ell hell (sPole ell hell n)*
        (Complex.exp (sPole ell hell n*(X:ℂ))*ContinuedUP.value .axial ell 1 (sPole ell hell n) X)*
        (Complex.exp (sPole ell hell n*(Y:ℂ))*ContinuedUP.value .axial ell 1 (sPole ell hell n) Y) := by
  simp only [residueValue,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem centerLeading_norm {n : ℕ} {F : ℝ}
    (hF : ‖(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹‖ ≤ F) :
    ‖centerLeading n‖ ≤ F/realCenter n := by
  have hR := realCenter_pos n
  have hp : ‖(1:ℂ)/(4*(Real.pi:ℂ))‖ ≤ 1 := by
    rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity : 0 < 4*Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hid : centerLeading n = -((1/(4*(Real.pi:ℂ)))*(PhysicalIncidenceN1.mu (PhysicalQNM.center n))⁻¹/(realCenter n:ℂ)) := by
    simp only [centerLeading,div_eq_mul_inv,mul_inv_rev,one_mul,neg_mul]
    ring
  rw [hid,norm_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hF) hR.le

/-- ACTUAL full radial residue, spatially normalized at fixed X,Y>0.
The frozen actual radial rates are consumed, rather than assumed. -/
theorem actual_normalized_radial_residue_rate (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖Complex.exp (sPole ell hell n*((X+Y:ℝ):ℂ))*residueValue ell hell n X Y+centerLeading n‖ ≤
        C/(realCenter n*Real.sqrt (realCenter n)) := by
  obtain ⟨Ne,Ce,hCe,hE⟩ := actual_center_excitation_rate ell hell
  obtain ⟨Nr,Cr,_hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rx,CX,_hRx,hCX,hxr⟩ := QNMActualRadial.actual_physical_positive_rows ell hell width_pos hX
  obtain ⟨Ry,CY,_hRy,hCY,hyr⟩ := QNMActualRadial.actual_physical_positive_rows ell hell width_pos hY
  obtain ⟨Nc,hcut⟩ := index_cutoff ell (max Rx Ry) 1
  let F := PhysicalIncidenceN1.muBound (height+2)
  let K := CX*(1+CY)+CY
  let M := (1+CX)*(1+CY)
  let C := Ce*M+F*K
  have hF : 0 < F := Real.exp_pos _
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨max Ne (max Nr Nc),C,by dsimp [C]; positivity,?_⟩
  intro n hn
  have hne : Ne ≤ n := (le_max_left _ _).trans hn
  have hnr : Nr ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnc : Nc ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hRp := realCenter_pos n
  have hf := hroot n hnr
  obtain ⟨hrxy,_hP,hr1,_⟩ := hcut n hnc
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖ ≤ height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      ball_subset_closedBall (center_disk_interior n hf.mem_disk)
  have hcenter : ‖PhysicalQNM.center n+(realCenter n:ℂ)‖ ≤ height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      ball_subset_closedBall (center_disk_interior n (mem_closedBall_self radius_pos.le))
  have hd := (center_disk_plus_bank n _ hf.mem_disk).2.2.1.le
  have hx := (hxr (realCenter n) ((le_max_left _ _).trans hrxy) _ hs hd).1
  have hy := (hyr (realCenter n) ((le_max_right _ _).trans hrxy) _ hs hd).1
  have hsq := PhysicalIncidenceN1.rate_control hr1
  let ux := Complex.exp (sPole ell hell n*(X:ℂ))*ContinuedUP.value .axial ell 1 (sPole ell hell n) X
  let uy := Complex.exp (sPole ell hell n*(Y:ℂ))*ContinuedUP.value .axial ell 1 (sPole ell hell n) Y
  have hb := two_factor_error (by positivity : 0 ≤ 1/Real.sqrt (realCenter n))
    ((div_le_one hsq.1).mpr hsq.2.1) hCX.le hCY.le
    (by simpa only [div_eq_mul_inv,one_mul] using hx)
    (by simpa only [div_eq_mul_inv,one_mul] using hy)
  have hl := centerLeading_norm (PhysicalIncidenceN1.mu_norm_bounds hcenter).2
  rw [weighted_residue_dictionary]
  change ‖-excitation ell hell (sPole ell hell n)*ux*uy+centerLeading n‖ ≤ _
  have hid : -excitation ell hell (sPole ell hell n)*ux*uy+centerLeading n =
      -((excitation ell hell (sPole ell hell n)-centerLeading n)*(ux*uy)+centerLeading n*(ux*uy-1)) := by ring
  rw [hid,norm_neg]
  calc
    _ ≤ ‖excitation ell hell (sPole ell hell n)-centerLeading n‖*‖ux*uy‖+
      ‖centerLeading n‖*‖ux*uy-1‖ := by
        simpa only [norm_mul] using (norm_add_le
          ((excitation ell hell (sPole ell hell n)-centerLeading n)*(ux*uy)) (centerLeading n*(ux*uy-1)))
    _ ≤ (Ce/(realCenter n*Real.sqrt (realCenter n)))*M+
      (F/realCenter n)*(K*(1/Real.sqrt (realCenter n))) := add_le_add
      (mul_le_mul (hE n hne) hb.2 (norm_nonneg _) (by positivity))
      (mul_le_mul hl hb.1 (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [C]; ring

end RWZ.PhysicalQNMExcitation
