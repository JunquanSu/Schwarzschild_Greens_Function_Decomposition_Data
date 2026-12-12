import RWZ.QNMFirstCorrectionExcitationQuotient
import RWZ.QNMFirstCorrectionSelectedDerivative

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Actual physical excitation at the EXISTING selected simple roots,
including its first coefficient and O(1/R^2) remainder. Actual numerator,
actual frequency derivative, normalizer and bank are all discharged
internally. The source+1 s-Green residue has the opposite sign. -/
theorem actual_selected_excitation_first (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖PhysicalQNMExcitation.excitation ell hell (sPole ell hell n)-
        firstExcitationModel ell (realCenter n) (sPole ell hell n)‖≤C/(realCenter n)^2 := by
  obtain ⟨Nr,Cr,hCr,hroots⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rb,CB,hRb,hCB,hB⟩ := actual_reflected_numerator_first ell hell width_pos
  obtain ⟨Nd,CD,hCD,hder⟩ := actual_selected_hat_derivative_first ell hell
  obtain ⟨Ni,hcut⟩ := index_cutoff ell Rb CD
  let C := CB+correctedHBound ell (height+2)*CD
  have hM := corrected_H_bound_nonneg ell (height+2)
  refine ⟨max Nr (max Nd Ni),C,by dsimp [C];positivity,?_⟩
  intro n hn
  have hNr : Nr≤n := (le_max_left _ _).trans hn
  have hNd : Nd≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hNi : Ni≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hf := hroots n hNr
  obtain ⟨hRbR,hP,hR1,hsmall0⟩ := hcut n hNi
  have hin := center_disk_interior n hf.mem_disk
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖≤height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using ball_subset_closedBall hin
  have hd : ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1)
      (sPole ell hell n)-4*(π:ℂ)*I‖≤CD/realCenter n := hder n hNd
  have hsmall : CD/realCenter n≤1/32 := by
    calc
      _ = CD*(1/realCenter n) := by ring
      _ ≤ CD*(1/sqrt (realCenter n)) :=
        mul_le_mul_of_nonneg_left (PhysicalIncidenceN1.rate_control hR1).2.2.1 hCD.le
      _ = CD/sqrt (realCenter n) := by ring
      _ ≤ 1/32 := hsmall0
  have hD1 : 1≤‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1)
      (sPole ell hell n)‖ := by
    have hh := norm_sub_norm_le (4*(π:ℂ)*I)
      (deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1) (sPole ell hell n))
    rw [model_derivative_norm,norm_sub_rev] at hh
    linarith [hd.trans hsmall,Real.pi_gt_three]
  have hRo := PhysicalIncidenceN1.real_cutoff ell width_pos hP
  have hnrm := (horizon_critical_outer_leg_disk width_pos.le hRo hs).2.1
  have heq := PhysicalQNMExcitation.excitation_eq_hatted ell hell width_pos hP hin
    (center_disk_plus_bank n _ hf.mem_disk).2.2.1
    (regularizer_nonzero _ hf.plus_bank) hf.incidence_zero
  rw [heq]
  exact first_excitation_quotient_error ell hell hR1 hCB.le hCD.le hs hnrm hD1
    (hB (realCenter n) hRbR _ hs) hd

end RWZ.QNMFirstCorrection
