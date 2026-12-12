import RWZ.NonLatticeCutPoleFarHorizontal
import RWZ.NegativeRadialJostSplit

namespace RWZ.NonLatticeCutPole.Far
open Set MeasureTheory Filter Complex NegativeRadialJost
open scoped Topology

noncomputable def lineFlux (L : ℝ) (β : ℝ) (y x : ℝ) : ℂ :=
  Complex.exp (-(β:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L β y u)

noncomputable def flux (L : ℝ) (β : ℝ) (r : ℂ) : ℂ := lineFlux L β r.im r.re

theorem envelope_horizontal_split {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L β) :
    envelope L β (line y x)=1+(1/(β:ℂ))*((∫u in Iic x,density L β y u)-
      Complex.exp (-(β:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L β y u)) := by
  have hr : line y x∈domain (cutoff L β) := by simpa only [domain,mem_setOf_eq,line_re] using hx
  rw [envelope_equation hL hβ hr]
  congr 1
  have hdi := past_densities_integrable hL hβ y hx
  have hi := (past_integrable_iff (density L β y) x).mpr (integrableOn_Iic_iff_integrableOn_Iio.mp hdi.1)
  have hw := (past_integrable_iff (weightedDensity L β y) x).mpr (integrableOn_Iic_iff_integrableOn_Iio.mp hdi.2)
  unfold action
  calc
    _ = ∫t in Ioi 0,(1/(β:ℂ))*(density L β y (x-t)-
        Complex.exp (-(β:ℂ)*phase (line y x))*weightedDensity L β y (x-t)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [kernel,damping_phase_ratio β (line y x) t,density,weightedDensity,density,←line_shift]
      simp only [div_eq_mul_inv,neg_mul,Complex.exp_neg]
      ring
    _ = (1/(β:ℂ))*((∫t in Ioi 0,density L β y (x-t))-
        Complex.exp (-(β:ℂ)*phase (line y x))*(∫t in Ioi 0,weightedDensity L β y (x-t))) := by
      rw [integral_const_mul,integral_sub hi (hw.const_mul _),integral_const_mul]
    _ = _ := by rw [past_integral,past_integral]

theorem line_flux_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L β) :
    HasDerivAt (lineFlux L β y)
      (density L β y x-(β:ℂ)*((line y x)/(line y x-1))*lineFlux L β y x) x := by
  have ha := cutoff_ge_one L β
  have hp := phase_horizontal_hasDeriv (y:=y) (by linarith : x<0)
  have hE := (hp.const_mul (-(β:ℂ))).cexp
  have hW := horizontal_primitive_hasDeriv (weighted_density_continuousOn hL hβ y)
    (fun u hu=>(past_densities_integrable hL hβ y hu).2) hx
  have hd := hE.mul hW
  apply hd.congr_deriv
  have hc : Complex.exp (-(β:ℂ)*phase (line y x))*Complex.exp ((β:ℂ)*phase (line y x))=1 := by
    rw [neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  simp only [weightedDensity,lineFlux] at *
  simp only [mul_assoc,←mul_assoc,hc,one_mul]
  ring

theorem envelope_horizontal_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L β) :
    HasDerivAt (fun x : ℝ=>envelope L β (line y x))
      (((line y x)/(line y x-1))*lineFlux L β y x) x := by
  have ha := cutoff_ge_one L β
  have hp := phase_horizontal_hasDeriv (y:=y) (by linarith : x<0)
  have hE := (hp.const_mul (-(β:ℂ))).cexp
  have hG := horizontal_primitive_hasDeriv (density_continuousOn hL hβ y)
    (fun u hu=>(past_densities_integrable hL hβ y hu).1) hx
  have hW := horizontal_primitive_hasDeriv (weighted_density_continuousOn hL hβ y)
    (fun u hu=>(past_densities_integrable hL hβ y hu).2) hx
  have hd := ((hG.sub (hE.mul hW)).const_mul (1/(β:ℂ))).const_add 1
  have he : (fun x : ℝ=>envelope L β (line y x)) =ᶠ[𝓝 x]
      (fun x=>1+(1/(β:ℂ))*((∫u in Iic x,density L β y u)-
        Complex.exp (-(β:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L β y u))) := by
    filter_upwards [eventually_lt_nhds hx] with u hu
    exact envelope_horizontal_split hL hβ y hu
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  have hc : Complex.exp (-(β:ℂ)*phase (line y x))*Complex.exp ((β:ℂ)*phase (line y x))=1 := by
    rw [neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  have hn : (β:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  simp only [weightedDensity,lineFlux]
  simp only [←mul_assoc,hc,one_mul]
  have h1 : line y x-1≠0 := by
    intro hh
    have hh' := congrArg Complex.re hh
    simp only [sub_re,line_re,one_re,zero_re] at hh'
    linarith
  field_simp (disch := simp [hn,h1]) [hn,h1]
  ring

end RWZ.NonLatticeCutPole.Far
