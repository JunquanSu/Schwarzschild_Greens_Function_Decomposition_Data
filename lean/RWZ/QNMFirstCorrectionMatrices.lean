import RWZ.QNMFirstCorrectionFrequencyIntegral
import RWZ.QNMFirstCorrectionContour
import RWZ.QNMFirstCorrectionPassiveRectangle

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

noncomputable def matrix (a b c d : ℂ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (a • ContinuousLinearMap.fst ℂ ℂ ℂ+b • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (c • ContinuousLinearMap.fst ℂ ℂ ℂ+d • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem matrix_apply (a b c d : ℂ) (v : BesselFramePerturbationState) :
    matrix a b c d v=(a*v.1+b*v.2,c*v.1+d*v.2) := by simp [matrix]

theorem matrix_bound {a b c d : ℂ} {M : ℝ} (hM : 0≤M)
    (h1 : ‖a‖+‖b‖≤M) (h2 : ‖c‖+‖d‖≤M) : ‖matrix a b c d‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  rw [matrix_apply,Prod.norm_def]
  have hrow (p q : ℂ) (hpq : ‖p‖+‖q‖≤M) : ‖p*v.1+q*v.2‖≤M*‖v‖ := by
    have hp := mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg p)
    have hq := mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg q)
    have hm := mul_le_mul_of_nonneg_right hpq (norm_nonneg v)
    exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul];nlinarith only [hp,hq,hm])
  exact max_le (hrow a b h1) (hrow c d h2)

noncomputable def regularMatrix := matrix (-I) 1 1 I
noncomputable def crossMatrix := matrix (-1) (-2*I) 0 1
noncomputable def recessiveMatrix := matrix 0 (-1) 0 0

theorem regular_matrix_bound : ‖regularMatrix‖≤2 := by
  apply matrix_bound (by norm_num) <;> norm_num
theorem cross_matrix_bound : ‖crossMatrix‖≤3 := by
  apply matrix_bound (by norm_num) <;> norm_num [norm_mul]
theorem recessive_matrix_bound : ‖recessiveMatrix‖≤1 := by
  apply matrix_bound (by norm_num) <;> norm_num

noncomputable def sourceLambda (ell : ℕ) : ℂ := (1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ))
noncomputable def stokesScalar (ell : ℕ) : ℂ := -I*sourceLambda ell/2
noncomputable def firstMatrix (ell : ℕ) := (2*(alpha ell:ℂ)) • regularMatrix

theorem stokes_scalar_integral (ell : ℕ) :
    stokesScalar ell*regularDownwardRayIntegral=2*(alpha ell:ℂ) := by
  convert first_ray_lower_entry ell using 1 <;> dsimp [stokesScalar,sourceLambda] <;> ring

/-- Exact ACTUAL lifted frame, normalized W=-2, decomposed into the three
actual contour kernels. No asymptotic phase or matrix is an input. -/
theorem center_interaction_matrix (ell : ℕ) {R : ℝ} (hR : 0<R) (t : ℝ) :
    centerInteraction ell R t=
      (-sourceLambda ell/(2*(sqrt R:ℂ))) •
        (regularSquareKernel (rightPoint t) • regularMatrix+
         passiveKernel false (rightPoint t) • crossMatrix+
         passiveKernel true (rightPoint t) • recessiveMatrix) := by
  have hd : -besselFramePerturbationPoint 1 t=rightPoint t := by
    unfold besselFramePerturbationPoint rightPoint
    push_cast
    ring
  have hr : (sqrt R:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hR).ne'
  have hs : besselSecondSqrt (rightPoint t)≠0 := Complex.exp_ne_zero _
  apply ContinuousLinearMap.ext
  intro v
  simp only [centerInteraction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    lifted_kick_apply,regularMatrix,crossMatrix,recessiveMatrix,matrix_apply,
    columnProduct,besselFramePerturbationColumn,hd,besselMatchColumn,
    Bool.false_eq_true,if_false,if_true]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst,Prod.snd,smul_eq_mul]
  all_goals
    unfold firstPotential sourceLambda regularSquareKernel passiveKernel
    simp only [Bool.false_eq_true,if_false,if_true]
    field_simp [hr,hs]
    ring_nf
    simp [I_sq] <;> ring

end RWZ.QNMFirstCorrection
