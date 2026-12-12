import RWZ.QNMFirstCorrectionHorizonInnerIdentity
import RWZ.QNMFirstCorrectionOperatorBounds
import RWZ.HorizonPeriodLeadingModel

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonCorrectedCoordinates (ell : ℕ) (R : ℝ) :=
  ContinuousLinearMap.id ℂ RadialState+(1/(sqrt R:ℂ)) • horizonFirstMatrix ell
noncomputable def horizonCorrectedWave (ell : ℕ) (R : ℝ) :=
  (horizonCriticalTransferConnection false).comp
    ((horizonCorrectedCoordinates ell R).comp horizonCriticalTransferStartInverse)
noncomputable def horizonLongModel (ell : ℕ) (R δ : ℝ) (s : ℂ) :=
  horizonCriticalTransferJ.comp ((horizonCriticalTransferPlane (horizonCriticalScaled s R (δ*R))).comp
    ((horizonCorrectedWave ell R).comp ((horizonCriticalTransferPlaneInverse
      (horizonCriticalScaled s R (-δ*R))).comp horizonCriticalTransferJ)))

theorem horizon_corrected_wave_exact (ell : ℕ) (R : ℝ) (v : RadialState) :
    horizonCorrectedWave ell R v=(v.1,2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*v.1+v.2) := by
  simp only [horizonCorrectedWave,horizonCorrectedCoordinates,horizonFirstMatrix,
    firstMatrix,regularMatrix,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,horizonCriticalTransferStartInverse,
    horizon_critical_transfer_matrix_apply,horizon_critical_transfer_connection_end,matrix_apply,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst,Prod.snd,smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp [I_sq] <;> ring

theorem horizon_corrected_model_intertwine (ell : ℕ) (R δ : ℝ) (s : ℂ) (v : RadialState) :
    horizonLongModel ell R δ s
      (horizonCriticalTransferJ (horizonCriticalTransferLeadingFrame true (horizonCriticalScaled s R (-δ*R)) v))=
    horizonCriticalTransferJ (horizonCriticalTransferLeadingFrame false (horizonCriticalScaled s R (δ*R))
      (horizonCorrectedCoordinates ell R v)) := by
  simp only [horizonLongModel,ContinuousLinearMap.comp_apply,horizon_critical_transfer_J_twice,
    horizonCriticalTransferLeadingFrame,horizonCorrectedWave]
  rw [horizon_critical_transfer_plane_inverse,horizon_critical_transfer_connection_inverse]

theorem comp_bound (A B : RadialState →L[ℂ] RadialState) {c d : ℝ}
    (hA : ‖A‖≤c) (hB : ‖B‖≤d) (hc : 0≤c) : ‖A.comp B‖≤c*d :=
  (ContinuousLinearMap.opNorm_comp_le A B).trans (mul_le_mul hA hB (norm_nonneg _) hc)

theorem corrected_wave_bound (ell : ℕ) {R : ℝ} (hR : 1≤R) :
    ‖horizonCorrectedWave ell R‖≤6*(1+‖horizonFirstMatrix ell‖) := by
  have hC : ‖horizonCriticalTransferConnection false‖≤2 := by
    apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by norm_num)
    all_goals norm_num [besselAffineFrameMinus,besselAffineFramePlus,besselUnitConnectionPhase,norm_mul]
  have hI : ‖horizonCriticalTransferStartInverse‖≤3 := by
    apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by norm_num)
    all_goals norm_num [norm_mul]
  have hA : ‖horizonCorrectedCoordinates ell R‖≤1+‖horizonFirstMatrix ell‖ :=
    first_operator_bound (horizonFirstMatrix ell) hR
  exact (comp_bound _ _ hC (comp_bound _ _ hA hI (by positivity)) (by norm_num)).trans_eq (by ring)

theorem horizon_long_model_bound (ell : ℕ) {R δ : ℝ} {s : ℂ} (hR : 1≤R)
    (hstart : |(horizonCriticalScaled s R (-δ*R)).re|≤2)
    (hend : |(horizonCriticalScaled s R (δ*R)).re|≤2) :
    ‖horizonLongModel ell R δ s‖≤12*(Real.exp 2)^2*(1+‖horizonFirstMatrix ell‖) := by
  have hP := (horizon_critical_transfer_plane_bounds hend).1
  have hI := (horizon_critical_transfer_plane_bounds hstart).2
  have hJ : ‖horizonCriticalTransferJ‖≤1 := horizon_critical_transfer_J_opnorm
  have hW := corrected_wave_bound ell hR
  exact (comp_bound _ _ hJ (comp_bound _ _ hP
    (comp_bound _ _ hW (comp_bound _ _ hI hJ (by positivity)) (by positivity))
    (by positivity)) (by norm_num)).trans_eq (by ring)

end RWZ.QNMFirstCorrection
