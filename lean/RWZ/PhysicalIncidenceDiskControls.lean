import RWZ.PhysicalIncidenceDiskInstances

namespace RWZ.PhysicalIncidenceDisk.Controls
open Set Filter Metric GreenKernel
open scoped Topology

noncomputable def sample : ℂ := horizonDiskCenter 64 (1/4) 0+Complex.I*(1/16:ℂ)

theorem sample_mem : sample ∈ closedBall (horizonDiskCenter 64 (1/4) 0) (1/8) := by
  rw [mem_closedBall,dist_eq_norm]
  simp [sample]
  norm_num

theorem sample_wrong_raw_damping : (ExteriorJost.damping sample 1).re = -1/16 := by
  norm_num [sample,horizonDiskCenter,ExteriorJost.damping,ExteriorJost.speed,
    Complex.mul_re,Complex.mul_im]

theorem sample_actual_disk_analytic :
    AnalyticAt ℂ (diskA .axial 2 (by decide) 64 (1/4) (1/8) 1 1) sample :=
  diskA_analytic .axial 2 (by decide) 64 (1/4) 0 (1/8) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl rfl) (by norm_num [width,scale]) sample sample_mem

/-- The tilted fixed collar really does damp at this sample; the raw
original bank does not. No raw-UP identity is asserted at this point. -/
theorem sample_collar_damping :
    0 < (ExteriorCollar.damping sample
      (ExteriorCollar.collarTilt (width 1 (1/8)) (scale 64 (1/4))) 1).re := by
  norm_num [sample,horizonDiskCenter,width,scale,ExteriorCollar.damping,
    ExteriorCollar.speed,ExteriorCollar.collarTilt,Complex.mul_re,Complex.mul_im]

theorem raw_overlap_at_sample_rejected : ¬ 0 ≤ (ExteriorJost.damping sample 1).re := by
  rw [sample_wrong_raw_damping]
  norm_num

/-- Genuine original-bank identification at the negative real center,
including its closed bank value, uses the actual frozen Ainc. -/
theorem actual_center_overlap :
    diskA .axial 2 (by decide) 64 (1/4) (1/8) 1 1 (horizonDiskCenter 64 (1/4) 0) =
      PhysicalIncidence.Ainc .axial 2 (by decide) 1 (horizonDiskCenter 64 (1/4) 0) :=
  diskA_eq_actual_overlap .axial 2 (by decide) (b:=0)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by norm_num [width,scale]) (mem_closedBall_self (by norm_num))
    (by norm_num [horizonDiskCenter,ExteriorJost.damping,ExteriorJost.speed,
      Complex.mul_re,Complex.mul_im])

theorem omitted_center_shift_rejected :
    horizonDiskCenter 64 (1/4) 1 ∉ closedBall (-(scale 64 (1/4):ℂ)) (1/8) := by
  intro hs
  have hc : dist (horizonDiskCenter 64 (1/4) 1) (-(scale 64 (1/4):ℂ)) = 1 := by
    rw [dist_eq_norm,sub_neg_eq_add,center_offset]
    norm_num
  have hd := mem_closedBall.mp hs
  rw [hc] at hd
  norm_num at hd

theorem actual_anchor_fixed (s : ℂ) :
    HasDerivAt (fun _ : ℂ => ((1/scale 64 (1/4):ℝ):ℂ)) 0 s :=
  anchor_parameter_derivative 64 (1/4) s

theorem actual_tilt_fixed (s : ℂ) :
    HasDerivAt (fun _ : ℂ => (ExteriorCollar.collarTilt (width 1 (1/8)) (scale 64 (1/4)):ℂ)) 0 s :=
  tilt_parameter_derivative 64 (1/4) 1 (1/8) s

/-- Moving a height with the differentiation parameter produces a
nonzero chain term. It cannot be silently substituted for fixed h. -/
theorem moving_anchor_zero_derivative_rejected :
    ¬ HasDerivAt (fun t : ℝ => 1/(2-t)) 0 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1/(2-t)) (1/4) 0 := by
    convert (hasDerivAt_const (0:ℝ) 1).div
      ((hasDerivAt_const (0:ℝ) 2).sub (hasDerivAt_id 0)) (by norm_num) using 1; norm_num
  intro hw
  have he := hd.unique hw
  norm_num at he

/-- Planted free unit columns at X=0: H=U=1, H_X=s, U_X=-s.
This exact known normalization tests plus/sign/factor independently of
the physical disk bound. It is not a lower-bank nonzero-W assertion. -/
theorem free_row_normalization {s : ℂ} (hs : s ≠ 0) :
    RWZ.wronskian 1 s 1 (-s)/(-2*s) = 1 ∧
    ((1:ℂ)*1+(s/s)*1)/2 = 1 := by
  unfold RWZ.wronskian
  constructor
  · field_simp [hs]; ring
  · simp [hs]

theorem wrong_row_sign_factor_rejected :
    ((1:ℂ)*1-1*1)/2 ≠ 1 ∧
    ((1:ℂ)*1+1*1) ≠ 1 ∧
    -((1:ℂ)*1+1*1)/2 ≠ 1 := by norm_num

theorem wrong_cauchy_half_factor_rejected :
    ¬ ‖deriv (fun z : ℂ => z) 0‖ ≤ (1/2:ℝ) := by
  rw [deriv_id'']
  norm_num

/-- Upper control and holomorphy alone do not supply any root. -/
theorem upper_bound_no_zero_control :
    AnalyticOnNhd ℂ (fun _ : ℂ => (1:ℂ)) (closedBall 0 1) ∧
    (∀ s ∈ closedBall (0:ℂ) 1, ‖(1:ℂ)‖ ≤ (1:ℝ)) ∧
    ∀ s : ℂ, (fun _ : ℂ => (1:ℂ)) s ≠ 0 := by
  refine ⟨fun _ _ => analyticAt_const,fun _ _ => ?_,fun _ => one_ne_zero⟩
  norm_num

end RWZ.PhysicalIncidenceDisk.Controls

#print axioms RWZ.PhysicalIncidenceDisk.Controls.sample_actual_disk_analytic
#print axioms RWZ.PhysicalIncidenceDisk.Controls.actual_center_overlap
#print axioms RWZ.PhysicalIncidenceDisk.Controls.moving_anchor_zero_derivative_rejected
#print axioms RWZ.PhysicalIncidenceDisk.Controls.wrong_row_sign_factor_rejected

/-
Retained executable saved-input Notebook; no CAS output is a Lean premise.
PHYSICAL_INCIDENCE_DISK_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual whole-disk physical incidence: fixed geometry and normalization controls", "Title"],
Cell["The Lean functions use the unchanged canonical horizon and frozen collar family. Exact planted scalar controls here test normalization, fixed versus moving geometry, genuine raw-bank overlap and Cauchy factors. They do not prove physical matching, roots, a lower bound or inverse incidence; physical row bounds and analyticity are established in Lean. Fixed n,a,r,B determine h and tilt before parameter differentiation.", "Text"],
Cell[BoxData["ClearAll[ss,hh,rr,ww,t,kk,ff,cc];\nchecks=Association[];\nck[name_,prop_]:=(checks[name]=TrueQ[prop]);\nass=Element[ss,Complexes]&&ss!=0;\nH=1; HX=ss; U=1; UX=-ss; q2=UX/(-ss);\nwr=FullSimplify[H UX-U HX,Assumptions->ass];\naa=FullSimplify[(H q2+(HX/ss)U)/2,Assumptions->ass];\nck[\"free ordered W\",wr===-2 ss];\nck[\"normalized second row plus and half\",aa===1];\nck[\"Wronskian quotient\",FullSimplify[wr/(-2 ss),Assumptions->ass]===1];\nck[\"wrong minus row rejected\",FullSimplify[(H q2-(HX/ss)U)/2,Assumptions->ass]===0];\nck[\"missing half rejected\",FullSimplify[H q2+(HX/ss)U,Assumptions->ass]===2];\nck[\"wrong W sign rejected\",FullSimplify[wr/(2 ss),Assumptions->ass]===-1];\nrr=64/2+1/4; rad=1/8; big=1; ww=big+rad+1; eta=-2(ww+1)/rr;\ncc=-rr; sample=cc+I/16;\nck[\"actual collar cutoff\",rr>=8(ww+1)];\nck[\"sample lies in target disk\",Abs[sample-cc]<=rad];\nck[\"raw wrong damping rejected\",Re[sample I]===-1/16];\nck[\"fixed collar damping positive\",Re[sample(eta+I)]===99/16];\nck[\"omitted imaginary center shift rejected\",Abs[(-rr+I)-(-rr)]>rad];\nck[\"full shifted disk triangle coverage\",big+rad<ww];\nck[\"fixed anchor derivative zero\",D[1/rr,ss]===0];\nck[\"fixed tilt derivative zero\",D[eta,ss]===0];\nck[\"moving anchor derivative rejected\",(D[1/(2-t),t]/.t->0)===1/4];\nck[\"moving tilt derivative rejected\",(D[-2(1+1)/(2-t),t]/.t->0)===-1];\nck[\"fixed anchor uniform exponent\",FullSimplify[(rr+hh)/rr<=2,Assumptions->Element[hh,Reals]&&0<=hh<=1]];\nck[\"quarter Cauchy constants\",1/(1/8)===8&&2/(1/8)===16];\nck[\"good Cauchy constants\",1/(1/32)===32&&2/(1/32)===64];\nck[\"center Cauchy half factor rejected\",1>1/2];\nck[\"s to k derivative Jacobian\",FullSimplify[D[ff[-I kk],kk]+I Derivative[1][ff][-I kk]]===0];\nck[\"bounded analytic constant has no root\",Abs[1]===1&&1!=0];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_DISK_NOTEBOOK_END
-/
