import RWZ.QNMFirstCorrectionRootRate

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- First shift of the EXISTING selected actual physical simple roots.
Root existence/selection, old displacement and desired first-model
residual are all internally discharged. No fitted coefficient or first
physical matching hypothesis occurs in this final consumer. -/
theorem actual_selected_root_first (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖(sPole ell hell n-center n)-firstRootShift ell (realCenter n)‖≤C/realCenter n := by
  obtain ⟨Nr,Cr,hCr,hroots⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rf,Cf,hRf,hCf,hfirst⟩ := actual_incidence_first ell hell width_pos
  obtain ⟨Ni,hcut⟩ := index_cutoff ell Rf Cr
  let D := Cr/(2*π)
  let C := (Cf+(4*π*D)^2+2*‖rootProfileCoefficient ell‖*(4*π*D))/(4*π)
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨max Nr Ni,C,by dsimp [C];positivity,?_⟩
  intro n hn
  have hNr : Nr≤n := (le_max_left _ _).trans hn
  have hNi : Ni≤n := (le_max_right _ _).trans hn
  have hf := hroots n hNr
  have hRfR : Rf≤realCenter n := (hcut n hNi).1
  have hsn : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
      ball_subset_closedBall (center_disk_interior n hf.mem_disk)
  have hres : ‖firstIncidenceModel ell (realCenter n) (sPole ell hell n)‖≤Cf/realCenter n := by
    have he := hfirst (realCenter n) hRfR (sPole ell hell n) hsn
    change ‖centeredFamily ell hell n (sPole ell hell n)-
      firstIncidenceModel ell (realCenter n) (sPole ell hell n)‖≤Cf/realCenter n at he
    rwa [hf.zero,zero_sub,norm_neg] at he
  have hd : ‖sPole ell hell n-center n‖≤D/sqrt (realCenter n) :=
    hf.displacement.trans_eq (by dsimp [D];ring)
  exact root_refinement_from_residual ell n (realCenter_pos n) hCf.le hD hf.mem_disk hd hres

end RWZ.QNMFirstCorrection
