import RWZ.BesselBoundsRays
import RWZ.BesselMatchIntegrableWeight

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology ComplexConjugate

/-- Actual J1 on the real line, obtained from the frozen entire I1 series. -/
noncomputable def jOne (y : ℝ) : ℝ := (-I*besselI1 (I*(y:ℂ))).re

theorem iOne_conjugate (z : ℂ) : besselI1 (conj z)=conj (besselI1 z) := by
  unfold besselI1
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  have hc : conj (besselRegularCoeff n)=besselRegularCoeff n := by
    unfold besselRegularCoeff
    have h2 : conj (2:ℂ)=(2:ℂ) := by apply Complex.ext <;> norm_num
    simp only [map_inv₀,map_mul,map_pow,map_natCast,h2]
  simp only [map_mul,map_pow,hc]

theorem iOne_odd (z : ℂ) : besselI1 (-z)= -besselI1 z := by
  rw [bessel_I1_eq_aux,bessel_I1_eq_aux]
  simp only [neg_sq,neg_div]
  ring

theorem iOne_imaginary (y : ℝ) : (besselI1 (I*(y:ℂ))).re=0 := by
  have hc : conj (besselI1 (I*(y:ℂ)))= -besselI1 (I*(y:ℂ)) := by
    rw [←iOne_conjugate]
    simpa only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul] using iOne_odd (I*(y:ℂ))
  have hr := congrArg Complex.re hc
  simp only [Complex.conj_re,Complex.neg_re] at hr
  linarith

theorem iOne_jOne (y : ℝ) : besselI1 (I*(y:ℂ))=I*(jOne y:ℂ) := by
  apply Complex.ext
  · simpa [Complex.mul_re] using iOne_imaginary y
  · simp [jOne,Complex.mul_re,Complex.mul_im]

theorem jOne_continuous : Continuous jOne := by
  unfold jOne
  have hc : Continuous besselI1 := continuous_iff_continuousAt.mpr
    (fun z => (bessel_I1_analytic z).continuousAt)
  fun_prop

theorem jOne_zero : jOne 0=0 := by simp [jOne,bessel_I1_zero]

theorem jOne_derivative_zero : HasDerivAt jOne (1/2:ℝ) 0 := by
  have hb : HasDerivAt besselI1 (1/2:ℂ) 0 := by
    simpa [besselI1First,bessel_aux_zero,besselRegularAuxCoeff] using bessel_I1_hasDerivAt 0
  have hb' : HasDerivAt besselI1 (1/2:ℂ) (I*(0:ℂ)) := by simpa using hb
  have hi := ((hb'.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul I)).comp_ofReal).const_mul (-I)
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hi
  convert hr using 1 <;> simp [jOne,Function.comp_def,neg_mul,Complex.mul_re,Complex.mul_im]

theorem jOne_norm (y : ℝ) : |jOne y|=‖besselI1 (I*(y:ℂ))‖ := by
  rw [iOne_jOne,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Finite origin part, from continuity of the actual entire series. -/
theorem jOne_origin_bound : ∃M : ℝ,0<M ∧ ∀y∈Icc (0:ℝ) 1,|jOne y|≤M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (jOne_continuous.abs.continuousOn (s:=Icc (0:ℝ) 1))
  refine ⟨|K|+1,by positivity,?_⟩
  intro y hy
  exact (hK ⟨y,hy,rfl⟩).trans (by linarith [le_abs_self K])

/-- Actual oscillatory energy implies J1^2 <= const/y on the whole tail. -/
theorem jOne_tail_bound : ∃M : ℝ,0<M ∧ ∀y : ℝ,1≤y → y*(jOne y)^2≤M := by
  let K := Real.exp (3/4)*besselBoundsAnchor false true
  refine ⟨K+1,by
    have hk : 0≤K := mul_nonneg (Real.exp_pos _).le (bessel_bounds_anchor_nonneg false true)
    linarith,?_⟩
  intro y hy
  have hs := bessel_bounds_ray_slit true hy
  have hb := bessel_bounds_actual_ray_energy false true hy
  have hroot : ‖besselSecondSqrt (I*(y:ℂ))‖^2=y := by
    have he := congrArg norm (bessel_second_sqrt_sq (z:=I*(y:ℂ)) (by simpa [besselBoundsDirection] using hs))
    simpa [norm_pow,norm_mul,abs_of_nonneg (show 0≤y by linarith)] using he
  have hval : ‖besselBoundsState false (besselBoundsDirection true*(y:ℂ))‖^2=
      y*(jOne y)^2 := by
    simp only [besselBoundsState,besselBoundsRaw,Bool.false_eq_true,if_false,besselBoundsDirection,if_true,norm_mul,mul_pow]
    rw [hroot,←jOne_norm,sq_abs]
  have hn : ‖besselBoundsState false (besselBoundsDirection true*(y:ℂ))‖^2≤K := by
    dsimp only [besselBoundsEnergy] at hb
    dsimp only [K]
    nlinarith only [hb,sq_nonneg ‖besselBoundsFirst false (besselBoundsDirection true*(y:ℂ))‖]
  rw [hval] at hn
  linarith

end RWZ.QNMFirstCorrection
