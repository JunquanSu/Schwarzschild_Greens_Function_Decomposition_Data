import RWZ.SpecialFrequencyCOCandidate
import Mathlib.Analysis.Normed.Field.Lemmas

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-- Principal radial Log, not a periodic reset: the unbounded imaginary
coordinate forces BOTH radial denominators to infinity on a vertical ray. -/
theorem co_radial_im_bounds {X : ℂ} (hX : 0 < X.re) :
    |X.im| ≤ ‖exteriorComplexRho X‖+Real.pi ∧
    |X.im| ≤ ‖exteriorComplexRho X-1‖+Real.pi := by
  have hi := exterior_complex_inverse X hX
  have he : X.im = (exteriorComplexRho X).im+Complex.arg (exteriorComplexRho X-1) := by
    simpa only [exterior_tortoise_im] using (congrArg Complex.im hi.2).symm
  rw [he]
  constructor
  · exact (abs_add _ _).trans (add_le_add (Complex.abs_im_le_norm _) (Complex.abs_arg_le_pi _))
  · have hb := Complex.abs_im_le_norm (exteriorComplexRho X-1)
    simp only [Complex.sub_im,Complex.one_im,sub_zero] at hb
    exact (abs_add _ _).trans (add_le_add hb (Complex.abs_arg_le_pi _))

theorem co_vertical_inverse_zero {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun t => (exteriorComplexRho (exteriorRayPoint h 0 σ t))⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun t => (exteriorComplexRho (exteriorRayPoint h 0 σ t)-1)⁻¹) atTop (𝓝 0) := by
  have hx (t : ℝ) : 0 < (exteriorRayPoint h 0 σ t).re := by
    simpa only [exterior_ray_re,zero_mul,add_zero] using hh
  have ht : Tendsto (fun t : ℝ => t-Real.pi) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b+Real.pi)] with t ht
    linarith
  have hb1 : Tendsto (fun t => ‖exteriorComplexRho (exteriorRayPoint h 0 σ t)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
    have hb := (co_radial_im_bounds (hx t)).1
    rw [exterior_ray_abs_im h 0 hσ ht0] at hb
    linarith
  have hb2 : Tendsto (fun t => ‖exteriorComplexRho (exteriorRayPoint h 0 σ t)-1‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
    have hb := (co_radial_im_bounds (hx t)).2
    rw [exterior_ray_abs_im h 0 hσ ht0] at hb
    linarith
  exact ⟨tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hb1),
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hb2)⟩

theorem co_r_continuous : Continuous (fun (uv : ℂ × ℂ) => coR uv.1 uv.2) := by
  exact (continuous_const.mul continuous_fst).add (((continuous_iff_continuousAt.mpr (fun x => (coP.hasDerivAt x).continuousAt)).comp continuous_snd).div_const _)

theorem co_s_continuous : Continuous (fun (uv : ℂ × ℂ) => coS uv.1 uv.2) := by
  have hp := (continuous_iff_continuousAt.mpr (fun x => (coP.derivative.hasDerivAt x).continuousAt)).comp (continuous_snd : Continuous (fun uv : ℂ × ℂ => uv.2))
  unfold coS
  fun_prop

theorem co_vertical_envelope_units {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun t => coR (exteriorComplexRho (exteriorRayPoint h 0 σ t))⁻¹
      (exteriorComplexRho (exteriorRayPoint h 0 σ t)-1)⁻¹) atTop (𝓝 1) ∧
    Tendsto (fun t => coS (exteriorComplexRho (exteriorRayPoint h 0 σ t))⁻¹
      (exteriorComplexRho (exteriorRayPoint h 0 σ t)-1)⁻¹) atTop (𝓝 0) := by
  have hi := co_vertical_inverse_zero hh hσ
  have ht := hi.1.prodMk_nhds hi.2
  constructor
  · simpa [Function.comp_def,coR,coP] using (co_r_continuous.tendsto (0,0)).comp ht
  · simpa [Function.comp_def,coS] using (co_s_continuous.tendsto (0,0)).comp ht

/-- BOTH spatial rows; at s=-4 the vertical phase has constant modulus.
This proves outgoing normalization for the actual retained exterior inverse. -/
theorem co_vertical_unit_rows {h σ : ℝ} (hh : 0 < h) (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun t => coU (exteriorRayPoint h 0 σ t)/
      Complex.exp (4*exteriorRayPoint h 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t => coUPrime (exteriorRayPoint h 0 σ t)/
      (4*Complex.exp (4*exteriorRayPoint h 0 σ t))) atTop (𝓝 1) := by
  have hu := co_vertical_envelope_units hh hσ
  constructor
  · convert hu.1 using 1
    funext t
    dsimp [coU]
    field_simp
  · have ht := hu.1.add (hu.2.div_const 4)
    norm_num at ht
    convert ht using 1
    funext t
    dsimp [coUPrime]
    field_simp
    <;> ring

end RWZ
#print axioms RWZ.co_vertical_unit_rows
