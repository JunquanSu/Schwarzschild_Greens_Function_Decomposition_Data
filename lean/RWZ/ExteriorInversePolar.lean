import RWZ.ExteriorInverseHeightRoot

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def exteriorComplexTortoise (ρ : ℂ) : ℂ := ρ+Complex.log (ρ-1)

noncomputable def exteriorPolarRho (b φ : ℝ) : ℂ :=
  (1+b*Real.cos φ/Real.sin φ:ℝ)+(b:ℂ)*Complex.I

theorem exterior_polar_log {b φ : ℝ} (hb : 0 < b) (hφ : φ ∈ Ioo (0:ℝ) Real.pi) :
    Complex.log (((b*Real.cos φ/Real.sin φ:ℝ):ℂ)+(b:ℂ)*Complex.I) =
      (Real.log (b/Real.sin φ):ℂ)+(φ:ℂ)*Complex.I := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hr : 0 < b/Real.sin φ := div_pos hb hs
  have hex : Complex.exp ((φ:ℂ)*Complex.I) = (Real.cos φ:ℂ)+(Real.sin φ:ℂ)*Complex.I := by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  have hsC : Complex.sin (φ:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_sin]
    exact_mod_cast hs.ne'
  have he : (((b*Real.cos φ/Real.sin φ:ℝ):ℂ)+(b:ℂ)*Complex.I) =
      (b/Real.sin φ:ℝ)*Complex.exp ((φ:ℂ)*Complex.I) := by
    rw [hex]
    push_cast
    field_simp
    ring
  rw [he,Complex.log_ofReal_mul hr (Complex.exp_ne_zero _)]
  rw [Complex.log_exp]
  · simpa using (show -Real.pi < φ by linarith [hφ.1,Real.pi_pos])
  · simpa using hφ.2.le

theorem exterior_polar_slit {b φ : ℝ} (hb : 0 < b) : exteriorPolarRho b φ-1 ∈ Complex.slitPlane := by
  right
  simpa only [exteriorPolarRho,Complex.sub_im,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,Complex.one_im,
    mul_one,mul_zero,zero_add,sub_zero,add_zero] using hb.ne'

theorem exterior_polar_im (b φ : ℝ) : (exteriorPolarRho b φ).im = b := by
  simp only [exteriorPolarRho,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero]

theorem exterior_polar_tortoise {b φ : ℝ} (hb : 0 < b) (hφ : φ ∈ Ioo (0:ℝ) Real.pi) :
    exteriorComplexTortoise (exteriorPolarRho b φ) =
      ((1+b*Real.cos φ/Real.sin φ+Real.log (b/Real.sin φ):ℝ):ℂ)+(b+φ:ℝ)*Complex.I := by
  have hsub : exteriorPolarRho b φ-1 = (((b*Real.cos φ/Real.sin φ:ℝ):ℂ)+(b:ℂ)*Complex.I) := by
    unfold exteriorPolarRho
    push_cast
    ring
  rw [exteriorComplexTortoise,hsub,exterior_polar_log hb hφ]
  unfold exteriorPolarRho
  push_cast
  ring

noncomputable def exteriorUpperRho (h y : ℝ) : ℂ :=
  exteriorPolarRho (exteriorHeightRoot h y) (y-exteriorHeightRoot h y)

/-- Constructed inverse at EVERY upper right-halfplane point, with its
physical radial Log sheet stated and proved explicitly. -/
theorem exterior_upper_inverse (h y : ℝ) (hh : 0 < h) (hy : 0 < y) :
    exteriorUpperRho h y-1 ∈ Complex.slitPlane ∧ 0 < (exteriorUpperRho h y).im ∧
      exteriorComplexTortoise (exteriorUpperRho h y) = (h:ℂ)+(y:ℂ)*Complex.I := by
  have hr := exterior_height_root h y hh hy
  obtain ⟨hb,hφ0,hφπ⟩ := exterior_height_interval hr.1
  refine ⟨exterior_polar_slit hb,?_,?_⟩
  · simpa only [exteriorUpperRho,exterior_polar_im] using hb
  · have hi := exterior_polar_tortoise hb ⟨hφ0,hφπ⟩
    change exteriorComplexTortoise (exteriorPolarRho (exteriorHeightRoot h y) (y-exteriorHeightRoot h y)) = _
    rw [hi]
    have he : 1+exteriorHeightRoot h y*Real.cos (y-exteriorHeightRoot h y)/Real.sin (y-exteriorHeightRoot h y)+
      Real.log (exteriorHeightRoot h y/Real.sin (y-exteriorHeightRoot h y)) = h := hr.2
    rw [he]
    congr 1
    ring

end RWZ

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior inverse: physical principal-Log phases", "Title"], Cell["Assumptions: b>0, 0<phi<Pi. Positive scale b/sin(phi) and principal Log strip -Pi<Im<=Pi. Source: pinned mathlib Complex.log_exp / log_ofReal_mul in Analysis/SpecialFunctions/Complex/Log.lean; Appendix A. Wrong sign in the principal phase is explicitly rejected.", "Text"], Cell[BoxData["ClearAll[b,ph];ass=Element[{b,ph},Reals]&&b>0&&0<ph<Pi;v=b Cot[ph]+I b;\nchecks={FullSimplify[Exp[Log[b/Sin[ph]]+I ph]-v,Assumptions->ass]==0,FullSimplify[Arg[Cos[ph]+I Sin[ph]]-ph,Assumptions->ass]==0,FullSimplify[Im[1+v],Assumptions->ass]==b,FullSimplify[Re[1+v]+Log[b/Sin[ph]]-(1+b Cot[ph]+Log[b/Sin[ph]]),Assumptions->ass]==0,FullSimplify[(Log[v]-(Log[b/Sin[ph]]-I ph))/.{b->2,ph->Pi/4}]==I Pi/2};If[!And@@checks,Print[checks];Exit[2]];<|\"checks\"->Length[checks],\"passed\"->Count[checks,True]|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "5"}], ",", RowBox[{"\"passed\"", "", "5"}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
