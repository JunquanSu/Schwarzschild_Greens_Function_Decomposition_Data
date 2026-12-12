import RWZ.HorizonCriticalTransferGeometry
import RWZ.BesselAffineFramePerturbationUnits

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonCriticalTransferMatrix (a b c d : ℂ) : RadialState →L[ℂ] RadialState :=
  (a • ContinuousLinearMap.fst ℂ ℂ ℂ+b • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (c • ContinuousLinearMap.fst ℂ ℂ ℂ+d • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem horizon_critical_transfer_matrix_apply (a b c d : ℂ) (v : RadialState) :
    horizonCriticalTransferMatrix a b c d v=(a*v.1+b*v.2,c*v.1+d*v.2) := by
  simp [horizonCriticalTransferMatrix]

theorem horizon_critical_transfer_matrix_norm (a b c d : ℂ) (C : ℝ) (hC : 0≤C)
    (h0 : ‖a‖+‖b‖≤C) (h1 : ‖c‖+‖d‖≤C) : ‖horizonCriticalTransferMatrix a b c d‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  rw [horizon_critical_transfer_matrix_apply,Prod.norm_def]
  have hb (a b : ℂ) (h : ‖a‖+‖b‖≤C) : ‖a*v.1+b*v.2‖≤C*‖v‖ := by
    calc
      _ ≤ ‖a*v.1‖+‖b*v.2‖ := norm_add_le _ _
      _ = ‖a‖*‖v.1‖+‖b‖*‖v.2‖ := by rw [norm_mul,norm_mul]
      _ ≤ ‖a‖*‖v‖+‖b‖*‖v‖ := add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
      _ ≤ C*‖v‖ := by nlinarith [norm_nonneg v]
  exact max_le (hb a b h0) (hb c d h1)

noncomputable def horizonCriticalTransferPlane (z : ℂ) :=
  horizonCriticalTransferMatrix (Complex.exp (-z)) (Complex.exp z) (-Complex.exp (-z)) (Complex.exp z)
noncomputable def horizonCriticalTransferPlaneInverse (z : ℂ) :=
  horizonCriticalTransferMatrix (Complex.exp z/2) (-Complex.exp z/2) (Complex.exp (-z)/2) (Complex.exp (-z)/2)
noncomputable def horizonCriticalTransferConnection (start : Bool) :=
  horizonCriticalTransferMatrix (besselAffineFrameMinus false) (besselAffineFrameMinus true)
    (besselAffineFramePlus start false) (besselAffineFramePlus start true)
noncomputable def horizonCriticalTransferStartInverse :=
  horizonCriticalTransferMatrix (2*Complex.I) 1 (-1) Complex.I
noncomputable def horizonCriticalTransferWaveMap :=
  (horizonCriticalTransferConnection false).comp horizonCriticalTransferStartInverse
noncomputable def horizonCriticalTransferLeadingFrame (start : Bool) (z : ℂ) :=
  (horizonCriticalTransferPlane z).comp (horizonCriticalTransferConnection start)
noncomputable def horizonCriticalTransferLeadingOperator (s : ℂ) (R : ℝ) :=
  horizonCriticalTransferJ.comp ((horizonCriticalTransferPlane (horizonCriticalScaled s R (sqrt R))).comp
    (horizonCriticalTransferWaveMap.comp ((horizonCriticalTransferPlaneInverse (horizonCriticalScaled s R (-sqrt R))).comp
      horizonCriticalTransferJ)))

theorem horizon_critical_transfer_plane_inverse (z : ℂ) (v : RadialState) :
    horizonCriticalTransferPlaneInverse z (horizonCriticalTransferPlane z v)=v := by
  have he : Complex.exp z*Complex.exp (-z)=1 := by rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  simp only [horizonCriticalTransferPlaneInverse,horizonCriticalTransferPlane,horizon_critical_transfer_matrix_apply]
  apply Prod.ext <;> dsimp only
  · linear_combination v.1*he
  · linear_combination v.2*he

/-- Coefficients are calculated from the actual endpoint unit formulas;
start/end phases and the row order are fixed before the wave map is formed. -/
theorem horizon_critical_transfer_connection_start (v : RadialState) :
    horizonCriticalTransferConnection true v=(-Complex.I*v.1+v.2,-v.1-2*Complex.I*v.2) := by
  simp only [horizonCriticalTransferConnection,horizon_critical_transfer_matrix_apply,
    besselAffineFrameMinus,besselAffineFramePlus,besselUnitConnectionPhase,if_true,Bool.false_eq_true,if_false]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp <;> ring

theorem horizon_critical_transfer_connection_end (v : RadialState) :
    horizonCriticalTransferConnection false v=(-Complex.I*v.1+v.2,v.1) := by
  simp only [horizonCriticalTransferConnection,horizon_critical_transfer_matrix_apply,
    besselAffineFrameMinus,besselAffineFramePlus,besselUnitConnectionPhase,if_true,Bool.false_eq_true,if_false]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp <;> ring

theorem horizon_critical_transfer_connection_inverse (v : RadialState) :
    horizonCriticalTransferStartInverse (horizonCriticalTransferConnection true v)=v := by
  rw [horizon_critical_transfer_connection_start]
  simp only [horizonCriticalTransferStartInverse,horizon_critical_transfer_matrix_apply]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp <;> ring

theorem horizon_critical_transfer_wave_map (v : RadialState) :
    horizonCriticalTransferWaveMap v=(v.1,2*Complex.I*v.1+v.2) := by
  simp only [horizonCriticalTransferWaveMap,ContinuousLinearMap.comp_apply,horizonCriticalTransferStartInverse,
    horizon_critical_transfer_matrix_apply,horizon_critical_transfer_connection_end]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp <;> ring

theorem horizon_critical_transfer_leading_frame_apply (start : Bool) (z : ℂ) (v : RadialState) :
    horizonCriticalTransferLeadingFrame start z v=
      (besselAffineFrameLeading false start false z*v.1+besselAffineFrameLeading false start true z*v.2,
       besselAffineFrameLeading true start false z*v.1+besselAffineFrameLeading true start true z*v.2) := by
  simp only [horizonCriticalTransferLeadingFrame,ContinuousLinearMap.comp_apply,horizonCriticalTransferPlane,
    horizonCriticalTransferConnection,horizon_critical_transfer_matrix_apply,besselAffineFrameLeading,if_true,
    Bool.false_eq_true,if_false]
  apply Prod.ext <;> dsimp only <;> ring

/-- Leading physical inner map intertwines both endpoint leading columns.
The two J factors are retained; plane wave order is (exp(-z),exp(z)). -/
theorem horizon_critical_transfer_leading_intertwine (s : ℂ) (R : ℝ) (v : RadialState) :
    horizonCriticalTransferLeadingOperator s R
      (horizonCriticalTransferJ (horizonCriticalTransferLeadingFrame true (horizonCriticalScaled s R (-sqrt R)) v))=
      horizonCriticalTransferJ (horizonCriticalTransferLeadingFrame false (horizonCriticalScaled s R (sqrt R)) v) := by
  simp only [horizonCriticalTransferLeadingOperator,ContinuousLinearMap.comp_apply,horizon_critical_transfer_J_twice,
    horizonCriticalTransferLeadingFrame,horizonCriticalTransferWaveMap]
  rw [horizon_critical_transfer_plane_inverse,horizon_critical_transfer_connection_inverse]

end RWZ
