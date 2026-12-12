import RWZ.QNMFirstRadialResidueRoots

namespace RWZ.QNMFirstRadialResidue
open Real Complex Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- ACTUAL all-position source residue first correction. Every profile,
excitation, pole, bank, inverse and frequency-size input is discharged
from frozen actual theorems. No desired matching/rate premise remains. -/
theorem actual_normalized_residue_model (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖QNMResidueAllPositions.normalizedResidue ell hell n X Y-
        firstResidueModel ell (realCenter n) (sPole ell hell n) X Y‖≤C/(realCenter n)^2 := by
  obtain ⟨Ne,CE,hCE,hE⟩ := QNMFirstCorrection.actual_selected_excitation_first ell hell
  obtain ⟨Nx,CX,hCX,hx⟩ := actual_root_profile_values ell hell hX
  obtain ⟨Ny,CY,hCY,hy⟩ := actual_root_profile_values ell hell hY
  obtain ⟨Nr,CR,_hCR,hroots⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Ni,hcut⟩ := index_cutoff ell 1 1
  let F := PhysicalIncidenceN1.muBound (height+2)
  let D := 1+F
  let K := CX*(D+CY)+D*CY
  let M := (D+CX)*(D+CY)
  let EM := 2*(1+‖(QNMFirstCorrection.alpha ell:ℂ)‖)*F
  let C := CE*M+EM*K
  have hF : 0<F := Real.exp_pos _
  have hD : 0<D := by dsimp [D];positivity
  have hK : 0<K := by dsimp [K];positivity
  have hM : 0<M := by dsimp [M];positivity
  have hEM : 0<EM := by dsimp [EM];positivity
  refine ⟨max Ne (max Nx (max Ny (max Nr Ni))),C,by dsimp [C];positivity,?_⟩
  intro n hn
  have hne := (le_max_left _ _).trans hn
  have hnx := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hny := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnr := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hni := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hf := hroots n hnr
  obtain ⟨_hR0,hP,hR1,_hsmall⟩ := hcut n hni
  have hRp := realCenter_pos n
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using center_disk_contained n _ hf.mem_disk
  have hpx := hx n hnx
  have hpy := hy n hny
  have htx := profile_value_bound ell hell hs X
  have hty := profile_value_bound ell hell hs Y
  have hp := QNMResidueAllPositions.product_error (by positivity : 0≤1/realCenter n)
    ((div_le_one hRp).mpr hR1)
    (by simpa only [div_eq_mul_inv,one_mul] using hpx)
    (by simpa only [div_eq_mul_inv,one_mul] using hpy) hCX.le hCY.le hD.le htx hty
  have hRo := PhysicalIncidenceN1.real_cutoff ell width_pos hP
  have hnrm := (horizon_critical_outer_leg_disk width_pos.le hRo hs).2.1
  have hEm := first_excitation_model_bound ell hR1 hs hnrm
  rw [normalized_source_dictionary]
  simp only [firstResidueModel,mul_assoc]
  let xy := (rootState ell hell n X).1*(rootState ell hell n Y).1
  let ab := profileValue ell (realCenter n) (sPole ell hell n) X*profileValue ell (realCenter n) (sPole ell hell n) Y
  let E := excitation ell hell (sPole ell hell n)
  let E0 := QNMFirstCorrection.firstExcitationModel ell (realCenter n) (sPole ell hell n)
  change ‖-E*xy-(-E0*ab)‖≤_
  rw [show -E*xy-(-E0*ab)= -((E-E0)*xy+E0*(xy-ab)) by ring,norm_neg]
  calc
    _ ≤ ‖E-E0‖*‖xy‖+‖E0‖*‖xy-ab‖ := by simpa only [norm_mul] using norm_add_le ((E-E0)*xy) (E0*(xy-ab))
    _ ≤ (CE/(realCenter n)^2)*M+(EM/realCenter n)*(K/realCenter n) := add_le_add
      (mul_le_mul (hE n hne) hp.2 (norm_nonneg _) (by positivity))
      (mul_le_mul hEm (hp.1.trans_eq (by dsimp [K];ring)) (norm_nonneg _) (by positivity))
    _ = C/(realCenter n)^2 := by dsimp [C];ring

end RWZ.QNMFirstRadialResidue
