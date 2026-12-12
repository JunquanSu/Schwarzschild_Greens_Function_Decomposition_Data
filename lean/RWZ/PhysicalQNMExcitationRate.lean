import RWZ.PhysicalQNMExcitationAlgebra

namespace RWZ.PhysicalQNMExcitation
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology

/-- Actual selected-root excitation rate. The selected point is proved
to be a physical simple zero by the frozen root theorem; derivative
smallness follows from its actual N1+Cauchy output and an automatic cutoff.
There is no caller-supplied root, matching or derivative-error premise. -/
theorem actual_excitation_rate (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖excitation ell hell (sPole ell hell n)-
        1/(4*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (sPole ell hell n)*sPole ell hell n)‖ ≤
          C/(realCenter n*Real.sqrt (realCenter n)) := by
  obtain ⟨Nr,Cr,hCr,hroot⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Rb,CB,_hRb,hCB,hB⟩ := actual_hatB_error ell hell width_pos
  let CD := (1+16*Real.pi)*Cr
  obtain ⟨Nc,hcut⟩ := index_cutoff ell Rb CD
  let C := CB+PhysicalIncidenceN1.uBound (height+2)*CD
  have hCD : 0 < CD := by dsimp [CD]; positivity
  have hC : 0 < C := by
    have hM : 0 ≤ PhysicalIncidenceN1.uBound (height+2) := by
      dsimp [PhysicalIncidenceN1.uBound,PhysicalIncidenceN1.muBound]; positivity
    dsimp [C]; positivity
  refine ⟨max Nr Nc,C,hC,?_⟩
  intro n hn
  have hf := hroot n ((le_max_left _ _).trans hn)
  obtain ⟨hRb,hP,hR1,hsmall⟩ := hcut n ((le_max_right _ _).trans hn)
  have hin := center_disk_interior n hf.mem_disk
  have hs : ‖sPole ell hell n+(realCenter n:ℂ)‖ ≤ height+2 := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using ball_subset_closedBall hin
  have hd : ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1)
      (sPole ell hell n)-4*(Real.pi:ℂ)*Complex.I‖ ≤ CD/Real.sqrt (realCenter n) :=
    hf.derivative_error
  have hd1 : 1 ≤ ‖deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1)
      (sPole ell hell n)‖ := by
    have hh := norm_sub_norm_le (4*(Real.pi:ℂ)*Complex.I)
      (deriv (PhysicalIncidenceProjector.hatA .axial ell hell (height+2) (realCenter n) 1) (sPole ell hell n))
    rw [PhysicalQNM.model_derivative_norm,norm_sub_rev] at hh
    linarith [hd.trans hsmall,Real.pi_gt_three]
  have hRo := PhysicalIncidenceN1.real_cutoff ell width_pos hP
  have hnrm := (horizon_critical_outer_leg_disk width_pos.le hRo hs).2.1
  have heq := excitation_eq_hatted ell hell width_pos hP hin
    (center_disk_plus_bank n _ hf.mem_disk).2.2.1
    (regularizer_nonzero _ hf.plus_bank) hf.incidence_zero
  rw [heq]
  exact hatted_excitation_error ell hell (realCenter_pos n) hCB.le hCD.le hs hnrm hd1
    (hB (realCenter n) hRb _ hs) hd

end RWZ.PhysicalQNMExcitation
