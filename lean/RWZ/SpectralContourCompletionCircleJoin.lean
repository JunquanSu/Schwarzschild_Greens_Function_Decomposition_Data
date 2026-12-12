import RWZ.SpectralContourCompletionCornerIntegral
import RWZ.SpectralContourCompletionLeftNotch

namespace RWZ.SpectralContourCompletion
open Real Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

noncomputable def semicircleDensity (f : ℂ→ℂ) (η R θ : ℝ) : ℂ :=
  cornerArcDerivative 1 η R θ•f (cornerArc 1 η R θ)
noncomputable def semicircleIntegral (f : ℂ→ℂ) (η R : ℝ) : ℂ :=
  ∫θ in (0:ℝ)..Real.pi,semicircleDensity f η R θ

theorem semicircle_left_reflection (f : ℂ→ℂ) (η R θ : ℝ) :
    semicircleDensity f η R (Real.pi-θ)=
      -(cornerArcDerivative (-1) η R θ•f (cornerArc (-1) η R θ)) := by
  have hp : cornerArc 1 η R (Real.pi-θ)=cornerArc (-1) η R θ := by
    simp only [cornerArc,Real.cos_pi_sub,Real.sin_pi_sub,one_mul,neg_one_mul]
    congr 1
    push_cast
    ring
  have hd : cornerArcDerivative 1 η R (Real.pi-θ)= -cornerArcDerivative (-1) η R θ := by
    simp only [cornerArcDerivative,Real.cos_pi_sub,Real.sin_pi_sub,one_mul,neg_one_mul]
    push_cast;ring
  simp only [semicircleDensity,hp,hd,neg_smul]

theorem semicircle_quarter_join (f : ℂ→ℂ) (η R : ℝ)
    (hright : IntervalIntegrable (semicircleDensity f η R) volume 0 (Real.pi/2))
    (hleft : IntervalIntegrable (fun θ=>cornerArcDerivative (-1) η R θ•f (cornerArc (-1) η R θ)) volume 0 (Real.pi/2)) :
    IntervalIntegrable (semicircleDensity f η R) volume 0 Real.pi ∧
      semicircleIntegral f η R=cornerArcIntegral f 1 η R-cornerArcIntegral f (-1) η R := by
  have he (θ : ℝ) : cornerArcDerivative (-1) η R θ•f (cornerArc (-1) η R θ)=
      -semicircleDensity f η R (Real.pi-θ) := by rw [semicircle_left_reflection,neg_neg]
  have hsecond : IntervalIntegrable (semicircleDensity f η R) volume (Real.pi/2) Real.pi := by
    have h := hleft.neg.comp_sub_left Real.pi
    change IntervalIntegrable (fun θ=> -(cornerArcDerivative (-1) η R (Real.pi-θ)•f (cornerArc (-1) η R (Real.pi-θ)))) volume _ _ at h
    simp_rw [he,neg_neg] at h
    simpa only [sub_sub_cancel,sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring] using h.symm
  refine ⟨hright.trans hsecond,?_⟩
  have hsub := intervalIntegral.integral_comp_sub_left (semicircleDensity f η R) (a:=0) (b:=Real.pi/2) Real.pi
  simp only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring] at hsub
  simp_rw [semicircle_left_reflection,intervalIntegral.integral_neg] at hsub
  have hj := intervalIntegral.integral_add_adjacent_intervals hright hsecond
  unfold semicircleIntegral cornerArcIntegral
  dsimp only [semicircleDensity] at hj hsub ⊢
  linear_combination -hj-hsub

theorem corner_paths_upper (f : ℂ→ℂ) (R : ℝ)
    (hleft : IntervalIntegrable (fun x=>f (point 1 x R)) volume (-R) 0)
    (hright : IntervalIntegrable (fun x=>f (point 1 x R)) volume R 0) :
    cornerPathIntegral f 1 1 R-cornerPathIntegral f (-1) 1 R=leftOuterUpper f R := by
  have hj := intervalIntegral.integral_add_adjacent_intervals hleft hright.symm
  have hs := intervalIntegral.integral_symm (μ:=volume) (f:=fun x=>f (point 1 x R)) (a:=R) (b:=0)
  unfold cornerPathIntegral leftOuterUpper
  simp only [one_mul,neg_one_mul]
  dsimp only [hEdge,vEdge]
  linear_combination -hj+hs

theorem corner_paths_lower (f : ℂ→ℂ) (R : ℝ)
    (hleft : IntervalIntegrable (fun x=>f (point 1 x (-R))) volume (-R) 0)
    (hright : IntervalIntegrable (fun x=>f (point 1 x (-R))) volume R 0) :
    cornerPathIntegral f 1 (-1) R-cornerPathIntegral f (-1) (-1) R=leftOuterLower f R := by
  have hj := intervalIntegral.integral_add_adjacent_intervals hleft hright.symm
  have hs := intervalIntegral.integral_symm (μ:=volume) (f:=fun x=>f (point 1 x (-R))) (a:=R) (b:=0)
  have hvr := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>f (point 1 R y)) (a:=0) (b:= -R)
  have hvl := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>f (point 1 (-R) y)) (a:=0) (b:= -R)
  unfold cornerPathIntegral leftOuterLower
  simp only [one_mul,neg_one_mul]
  dsimp only [hEdge,vEdge]
  linear_combination -hj+hs+I*hvr-I*hvl

end RWZ.SpectralContourCompletion
