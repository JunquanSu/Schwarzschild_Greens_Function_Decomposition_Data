import RWZ.HorizonExteriorState
import Mathlib.Analysis.Complex.Convex

/-! Straight paths stay on the ACTUAL proved strip sheet. Clipping only
extends the real path generator outside the time interval [0,1]. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonExteriorBridgeClip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem horizon_exterior_bridge_clip_continuous : Continuous horizonExteriorBridgeClip := by
  unfold horizonExteriorBridgeClip
  fun_prop

theorem horizon_exterior_bridge_clip_mem (t : ℝ) : horizonExteriorBridgeClip t∈Icc (0:ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem horizon_exterior_bridge_clip_eq {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    horizonExteriorBridgeClip t=t := by
  simp [horizonExteriorBridgeClip,min_eq_right ht.2,max_eq_right ht.1]

theorem horizon_exterior_bridge_strip_convex : Convex ℝ horizonExteriorStateStrip :=
  (convex_halfSpace_im_gt (-Real.pi)).inter (convex_halfSpace_im_lt Real.pi)

theorem horizon_exterior_bridge_strip_zero : (0:ℂ)∈horizonExteriorStateStrip := by
  exact ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩

theorem horizon_exterior_bridge_path_mem {X : ℂ} (hX : X∈horizonExteriorStateStrip) (t : ℝ) :
    (horizonExteriorBridgeClip t:ℂ)*X∈horizonExteriorStateStrip := by
  have hc := horizon_exterior_bridge_clip_mem t
  have h := horizon_exterior_bridge_strip_convex horizon_exterior_bridge_strip_zero hX
    (sub_nonneg.mpr hc.2) hc.1 (by ring : 1-horizonExteriorBridgeClip t+horizonExteriorBridgeClip t=1)
  simpa only [smul_zero,zero_add,Complex.real_smul] using h

noncomputable def horizonExteriorBridgeGenerator (p : Parity) (ell : ℕ) (s X : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  X • (radialFreeState+(s^2+horizonExteriorStateQ p ell ((horizonExteriorBridgeClip t:ℂ)*X)) • radialPotentialState)

theorem horizon_exterior_bridge_generator_apply (p : Parity) (ell : ℕ) (s X : ℂ) (t : ℝ) (v : RadialState) :
    horizonExteriorBridgeGenerator p ell s X t v =
      (X*v.2,X*(s^2+horizonExteriorStateQ p ell ((horizonExteriorBridgeClip t:ℂ)*X))*v.1) := by
  simp [horizonExteriorBridgeGenerator,radialFreeState,radialPotentialState,smul_eq_mul,mul_assoc]

theorem horizon_exterior_bridge_generator_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    Continuous (horizonExteriorBridgeGenerator p ell s X) := by
  have hc : Continuous (fun t : ℝ => (horizonExteriorBridgeClip t:ℂ)*X) :=
    (Complex.continuous_ofReal.comp horizon_exterior_bridge_clip_continuous).mul continuous_const
  have hq := (horizon_exterior_state_q_analytic p ell hell).continuousOn.comp_continuous
    hc (horizon_exterior_bridge_path_mem hX)
  unfold horizonExteriorBridgeGenerator
  fun_prop

theorem horizon_exterior_bridge_generator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (t : ℝ) :
    AnalyticOnNhd ℂ (fun X => horizonExteriorBridgeGenerator p ell s X t) horizonExteriorStateStrip := by
  intro X hX
  have hq := (horizon_exterior_state_q_analytic p ell hell _
    (horizon_exterior_bridge_path_mem hX t)).comp
    (f:=fun Y : ℂ => (horizonExteriorBridgeClip t:ℂ)*Y) (by fun_prop)
  unfold horizonExteriorBridgeGenerator
  fun_prop

theorem horizon_exterior_bridge_q_real (p : Parity) (ell : ℕ) (hell : 2≤ell) (x : ℝ) :
    horizonExteriorStateQ p ell (x:ℂ)=(physicalPotential p ell x:ℂ) := by
  rw [horizonExteriorStateQ,horizon_exterior_state_rho_real]
  cases p with
  | axial => exact complex_rw_real_exterior _ x
  | polar =>
    exact complex_zerilli_real_exterior _ x (by have h := multipole_L_bound ell hell; linarith)

end RWZ
