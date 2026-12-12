import RWZ.SpecialFrequencyStrengthContourFarIntegral
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace RWZ
open Set Filter Metric MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 2500000

noncomputable def strengthContourSegment (a z : ℂ) (t : ℝ) : ℂ := a+(t:ℂ)*(z-a)
noncomputable def strengthContourPrimitive (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, (z-a)*f (strengthContourSegment a z t)

/-- A primitive is CONSTRUCTED from source derivatives on an open
star-shaped domain. No exactness, homotopy, period or Stokes conclusion is
an input. This is used to compare the actual radial paths to circle arcs. -/
theorem strength_contour_construct_primitive {S : Set ℂ} {a : ℂ} {f fp : ℂ → ℂ}
    (hS : IsOpen S) (hstar : StarConvex ℝ a S)
    (hf : ∀ z∈S, HasDerivAt f (fp z) z) (hfp : ContinuousOn fp S)
    {z : ℂ} (hz : z∈S) : HasDerivAt (strengthContourPrimitive f a) (f z) z := by
  obtain ⟨r,hr,hrS⟩ := complex_horizon_buffered_ball hS hz
  let T : Set ℝ := Icc 0 1
  let C : Set (ℂ × ℝ) := closedBall z (2*r) ×ˢ T
  let φ := fun (p:ℂ × ℝ) => strengthContourSegment a p.1 p.2
  let F := fun (w:ℂ) (t:ℝ) => (w-a)*f (strengthContourSegment a w t)
  let G := fun (w:ℂ) (t:ℝ) => f (strengthContourSegment a w t)+
    (w-a)*(t:ℂ)*fp (strengthContourSegment a w t)
  have hm : MapsTo φ C S := by
    intro p hp
    simpa only [φ,strengthContourSegment,←Complex.real_smul] using
      hstar.add_smul_sub_mem (hrS hp.1) hp.2.1 hp.2.2
  have hcφ : Continuous φ := by dsimp [φ,strengthContourSegment]; fun_prop
  have hfc : ContinuousOn f S := fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have h0 := hfc.comp hcφ.continuousOn hm
  have h1 := hfp.comp hcφ.continuousOn hm
  have hFc : ContinuousOn (fun p:ℂ × ℝ => F p.1 p.2) C := by
    exact (continuous_fst.sub continuous_const).continuousOn.mul h0
  have hGc : ContinuousOn (fun p:ℂ × ℝ => G p.1 p.2) C := by
    exact h0.add (((continuous_fst.sub continuous_const).mul
      (Complex.continuous_ofReal.comp continuous_snd)).continuousOn.mul h1)
  have hC : IsCompact C := (isCompact_closedBall z (2*r)).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hC.bddAbove_image hGc.norm
  have htF (w:ℂ) (hw:w∈closedBall z (2*r)) : ContinuousOn (F w) T :=
    hFc.comp (by fun_prop : ContinuousOn (fun t:ℝ => (w,t)) T) (fun _ ht => ⟨hw,ht⟩)
  have htG (w:ℂ) (hw:w∈closedBall z (2*r)) : ContinuousOn (G w) T :=
    hGc.comp (by fun_prop : ContinuousOn (fun t:ℝ => (w,t)) T) (fun _ ht => ⟨hw,ht⟩)
  have hzball : z∈closedBall z (2*r) := mem_closedBall_self (by positivity)
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict T) := by
    have hn : closedBall z (2*r) ∈ 𝓝 z := mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0:ℝ)<2*r))) ball_subset_closedBall
    filter_upwards [hn] with w hw
    exact (htF w hw).aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ᵐ t ∂(volume.restrict T), ∀ w∈ball z r, ‖G w t‖≤B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro w hw
    have hwc : w∈closedBall z (2*r) := (closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hw)
    exact hB ⟨(w,t),⟨hwc,ht⟩,rfl⟩
  have hdiff : ∀ᵐ t ∂(volume.restrict T), ∀ w∈ball z r, HasDerivAt (fun q=>F q t) (G w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro w hw
    have hwc : w∈closedBall z (2*r) := (closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hw)
    have hφ : HasDerivAt (fun q:ℂ => strengthContourSegment a q t) (t:ℂ) w := by
      simpa [strengthContourSegment] using (((hasDerivAt_id w).sub_const a).const_mul (t:ℂ)).const_add a
    have hmem : φ (w,t) ∈ S := hm (show (w,t)∈C from ⟨hwc,ht⟩)
    change strengthContourSegment a w t∈S at hmem
    have hh := (hf (strengthContourSegment a w t) hmem).comp w hφ
    convert ((hasDerivAt_id w).sub_const a).mul hh using 1
    dsimp [F,G]
    ring
  have hint : IntegrableOn (fun _:ℝ=>B) T := integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hr hmeas
    (htF z hzball).integrableOn_Icc ((htG z hzball).aestronglyMeasurable measurableSet_Icc)
    hbound hint hdiff
  let q := fun t:ℝ => (t:ℂ)*f (strengthContourSegment a z t)
  have hq (t:ℝ) (ht:t∈T) : HasDerivAt q (G z t) t := by
    have hφ : HasDerivAt (fun w:ℂ => a+w*(z-a)) (z-a) (t:ℂ) := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const (z-a)).const_add a
    have hmem : φ (z,t) ∈ S := hm (show (z,t)∈C from ⟨hzball,ht⟩)
    change strengthContourSegment a z t∈S at hmem
    have hh := ((hf (strengthContourSegment a z t) hmem).comp (t:ℂ) hφ).comp_ofReal
    convert (Complex.ofRealCLM.hasDerivAt (x:=t)).mul hh using 1
    dsimp [q,G,strengthContourSegment,Function.comp_def]
    ring
  have heq : (∫ t in T, G z t)=f z := by
    have hi : IntervalIntegrable (G z) volume 0 1 :=
      (htG z hzball).intervalIntegrable_of_Icc (by norm_num)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hq t (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht)) hi
    dsimp [T]
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),hh]
    simp [q,strengthContourSegment]
  rw [heq] at hd
  exact hd.2

end RWZ
