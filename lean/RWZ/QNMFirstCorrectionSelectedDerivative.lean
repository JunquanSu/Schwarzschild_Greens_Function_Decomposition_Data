import RWZ.QNMFirstCorrectionRootDerivativeModel
import RWZ.QNMFirstCorrectionCauchy

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

theorem root_disk_inner_width (n : ℕ) {s : ℂ} (hs : s∈closedBall (PhysicalQNM.center n) radius) :
    ‖s+(realCenter n:ℂ)‖≤height+1 := by
  have he : s+(realCenter n:ℂ)=(s-PhysicalQNM.center n)-I*(height:ℂ) := by unfold PhysicalQNM.center;ring
  have hd : ‖s-PhysicalQNM.center n‖≤radius := by simpa only [mem_closedBall,dist_eq_norm] using hs
  rw [he]
  have hm : ‖I*(height:ℂ)‖=height := by
    rw [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) height_clearance)]
  exact (norm_sub_le _ _).trans ((add_le_add hd hm.le).trans (by linarith only [radius_clearance]))

/-- SAME original centered actual family at the actual selected root.
R=realCenter(n) is FIXED in the derivative; both first-model residual and
analytic-error Cauchy bounds are internally discharged. The half-order
term cancels at the shifted zero, giving the sharper O(1/R) derivative. -/
theorem actual_selected_hat_derivative_first (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖deriv (centeredFamily ell hell n) (sPole ell hell n)-4*(π:ℂ)*I‖≤C/realCenter n := by
  obtain ⟨Nr,Cr,hCr,hroots⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rf,Cf,hRf,hCf,hfirst⟩ := actual_incidence_first ell hell width_pos
  have ha : 0<height+1 := by linarith only [height_clearance]
  obtain ⟨Rd,Cd,hRd,hCd,hcauchy⟩ := actual_incidence_error_cauchy ell hell ha
  have hwidth : (height+1)+1=height+2 := by ring
  rw [hwidth] at hcauchy
  obtain ⟨Ni,hcut⟩ := index_cutoff ell (max Rf Rd) Cr
  refine ⟨max Nr Ni,Cd+4*π*Cf,by positivity,?_⟩
  intro n hn
  have hf := hroots n ((le_max_left _ _).trans hn)
  have hcutR := (hcut n ((le_max_right _ _).trans hn)).1
  have hRfR : Rf≤realCenter n := (le_max_left _ _).trans hcutR
  have hRdR : Rd≤realCenter n := (le_max_right _ _).trans hcutR
  have hsn := root_disk_inner_width n hf.mem_disk
  have hwide : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := hsn.trans (by linarith)
  have hres : ‖firstIncidenceModel ell (realCenter n) (sPole ell hell n)‖≤Cf/realCenter n := by
    have he := hfirst (realCenter n) hRfR (sPole ell hell n) hwide
    change ‖centeredFamily ell hell n (sPole ell hell n)-
      firstIncidenceModel ell (realCenter n) (sPole ell hell n)‖≤Cf/realCenter n at he
    rwa [hf.zero,zero_sub,norm_neg] at he
  have hA : DifferentiableAt ℂ (centeredFamily ell hell n) (sPole ell hell n) :=
    (centeredFamily_analytic ell hell n hf.projector_admitted (sPole ell hell n)
      (center_disk_contained n _ hf.mem_disk)).differentiableAt
  have hd := hcauchy (realCenter n) hRdR (sPole ell hell n) hsn
  change ‖deriv (fun s=>centeredFamily ell hell n s-firstIncidenceModel ell (realCenter n) s)
    (sPole ell hell n)‖≤Cd/realCenter n at hd
  rw [deriv_sub hA (first_model_hasDerivAt ell (realCenter n) (sPole ell hell n)).differentiableAt] at hd
  have hm := model_derivative_residual_bound ell (realCenter_pos n) hres
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (deriv (firstIncidenceModel ell (realCenter n)) (sPole ell hell n)) _).trans
      ((add_le_add hd hm).trans_eq (by ring))

end RWZ.QNMFirstCorrection
