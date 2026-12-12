import RWZ.PhysicalHorizonPolesGlobal
import RWZ.HorizonSplitResidueParameter
import RWZ.HorizonLeftReflectionEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonHattedFactor (nu : ℂ) : ℂ := -Complex.sin ((2*π:ℂ)*nu)

theorem horizon_hatted_cos_lattice (N : ℕ) :
    Complex.cos ((N:ℂ)*(π:ℂ)) = (-1:ℂ)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Complex.cos_add_pi,ih,pow_succ]
    ring

theorem horizon_hatted_factor_lattice (N : ℕ) : horizonHattedFactor ((N:ℂ)/2) = 0 := by
  unfold horizonHattedFactor
  rw [show (2*π:ℂ)*((N:ℂ)/2) = (N:ℂ)*(π:ℂ) by ring,Complex.sin_nat_mul_pi,neg_zero]

theorem horizon_hatted_factor_derivative (N : ℕ) :
    HasDerivAt horizonHattedFactor (-2*(π:ℂ)*(-1:ℂ)^N) ((N:ℂ)/2) := by
  have h := ((Complex.hasDerivAt_sin ((2*π:ℂ)*((N:ℂ)/2))).comp ((N:ℂ)/2)
    ((hasDerivAt_id ((N:ℂ)/2)).const_mul (2*π:ℂ))).neg
  convert h using 1
  rw [show (2*π:ℂ)*((N:ℂ)/2) = (N:ℂ)*(π:ℂ) by ring,horizon_hatted_cos_lattice]
  ring

theorem horizon_hatted_factor_slope (N : ℕ) :
    Tendsto (fun nu : ℂ => horizonHattedFactor nu/(nu-(N:ℂ)/2))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-2*(π:ℂ)*(-1:ℂ)^N)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (horizon_hatted_factor_derivative N)
  have he : slope horizonHattedFactor ((N:ℂ)/2) =
      fun nu : ℂ => horizonHattedFactor nu/(nu-(N:ℂ)/2) := by
    funext nu
    rw [slope_def_field,horizon_hatted_factor_lattice,sub_zero]
  rwa [he] at h

theorem horizon_hatted_derivative_residue (d : PhysicalHorizonExpansion) (N : ℕ)
    (hN : 0 < N) (X : ℝ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*deriv (canonicalHorizon d s) X)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (physicalSourceResidue d.w N*deriv (canonicalHorizon d ((N:ℂ)/2)) X)) := by
  have ht := (continuous_snd.tendsto
    (physicalSourceResidue d.w N • canonicalHorizonState d ((N:ℂ)/2) X)).comp
      (canonical_horizon_full_state_residue d N hN X)
  have he (s : ℂ) : (canonicalHorizonState d s X).2 = deriv (canonicalHorizon d s) X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) s X).deriv.symm
  simpa only [Function.comp_def,Prod.smul_snd,smul_eq_mul,he] using ht

/-- Generic scalar regularization helper. Its only non-elementary premise
is an actual simple-residue limit, discharged for both physical rows. -/
theorem horizon_hatted_regularization_limit {F : ℂ → ℂ} (N : ℕ) (r : ℂ)
    (hr : Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*F s)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r)) :
    Tendsto (fun nu : ℂ => horizonHattedFactor nu*F (-nu))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (2*(π:ℂ)*(-1:ℂ)^N*r)) := by
  have hn : Tendsto (fun nu : ℂ => -nu) (𝓝[≠] ((N:ℂ)/2)) (𝓝[≠] (-((N:ℂ)/2))) := by
    simpa only [neg_one_mul] using horizon_linear_parameter_tendsto (-1) ((N:ℂ)/2) (by norm_num)
  rw [neg_div] at hr
  have hres : Tendsto (fun nu : ℂ => (nu-(N:ℂ)/2)*F (-nu))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 (-r)) := by
    convert (hr.comp hn).neg using 1
    funext nu
    dsimp only [Function.comp_apply]
    ring
  have hprod := (horizon_hatted_factor_slope N).mul hres
  have ht : Tendsto (fun nu : ℂ => horizonHattedFactor nu*F (-nu))
      (𝓝[≠] ((N:ℂ)/2)) (𝓝 ((-2*(π:ℂ)*(-1:ℂ)^N)*(-r))) := by
    apply hprod.congr'
    filter_upwards [self_mem_nhdsWithin] with nu hnu
    have hne : nu-(N:ℂ)/2 ≠ 0 := sub_ne_zero.mpr hnu
    change horizonHattedFactor nu/(nu-(N:ℂ)/2)*((nu-(N:ℂ)/2)*F (-nu)) = _
    rw [←mul_assoc,div_mul_cancel₀ _ hne]
  have he : (-2*(π:ℂ)*(-1:ℂ)^N)*(-r) = 2*(π:ℂ)*(-1:ℂ)^N*r := by ring
  simpa only [he] using ht

noncomputable def horizonHattedLatticeValue (d : PhysicalHorizonExpansion) (N : ℕ) (X : ℝ) : ℂ :=
  limUnder (𝓝[≠] ((N:ℂ)/2)) (fun nu : ℂ => horizonHattedFactor nu*canonicalHorizon d (-nu) X)

noncomputable def horizonHattedLatticeDerivative (d : PhysicalHorizonExpansion) (N : ℕ) (X : ℝ) : ℂ :=
  limUnder (𝓝[≠] ((N:ℂ)/2)) (fun nu : ℂ => horizonHattedFactor nu*deriv (canonicalHorizon d (-nu)) X)

theorem horizon_hatted_lattice_value_limit (d : PhysicalHorizonExpansion) (N : ℕ)
    (hN : 0 < N) (X : ℝ) :
    Tendsto (fun nu : ℂ => horizonHattedFactor nu*canonicalHorizon d (-nu) X)
      (𝓝[≠] ((N:ℂ)/2))
      (𝓝 ((2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N)*canonicalHorizon d ((N:ℂ)/2) X)) := by
  convert horizon_hatted_regularization_limit N _ (canonical_horizon_residue d N hN X) using 1
  congr 1
  ring

theorem horizon_hatted_lattice_derivative_limit (d : PhysicalHorizonExpansion) (N : ℕ)
    (hN : 0 < N) (X : ℝ) :
    Tendsto (fun nu : ℂ => horizonHattedFactor nu*deriv (canonicalHorizon d (-nu)) X)
      (𝓝[≠] ((N:ℂ)/2))
      (𝓝 ((2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N)*deriv (canonicalHorizon d ((N:ℂ)/2)) X)) := by
  convert horizon_hatted_regularization_limit N _ (horizon_hatted_derivative_residue d N hN X) using 1
  congr 1
  ring

theorem horizon_hatted_lattice_value_eq (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    horizonHattedLatticeValue d N X =
      (2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N)*canonicalHorizon d ((N:ℂ)/2) X :=
  (horizon_hatted_lattice_value_limit d N hN X).limUnder_eq

theorem horizon_hatted_lattice_derivative_eq (d : PhysicalHorizonExpansion) (N : ℕ) (hN : 0 < N) (X : ℝ) :
    horizonHattedLatticeDerivative d N X =
      (2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N)*deriv (canonicalHorizon d ((N:ℂ)/2)) X :=
  (horizon_hatted_lattice_derivative_limit d N hN X).limUnder_eq

theorem horizon_hatted_lattice_spatial_derivative (d : PhysicalHorizonExpansion) (N : ℕ)
    (hN : 0 < N) (X : ℝ) :
    HasDerivAt (horizonHattedLatticeValue d N) (horizonHattedLatticeDerivative d N X) X := by
  have he : horizonHattedLatticeValue d N = fun Y =>
      (2*(π:ℂ)*(-1:ℂ)^N*physicalSourceResidue d.w N)*canonicalHorizon d ((N:ℂ)/2) Y :=
    funext (horizon_hatted_lattice_value_eq d N hN)
  rw [he,horizon_hatted_lattice_derivative_eq d N hN X]
  exact ((continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) ((N:ℂ)/2) X).differentiableAt.hasDerivAt).const_mul _

end RWZ
