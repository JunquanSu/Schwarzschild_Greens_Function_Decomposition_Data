import RWZ.NegativeRadialJostHorizontal

namespace RWZ.NegativeRadialJost
open Set MeasureTheory Filter Complex
open scoped Topology

noncomputable def lineFlux (L : ℝ) (N : ℕ) (y x : ℝ) : ℂ :=
  Complex.exp (-(N:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L N y u)

noncomputable def flux (L : ℝ) (N : ℕ) (r : ℂ) : ℂ := lineFlux L N r.im r.re

theorem envelope_horizontal_split {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L N) :
    envelope L N (line y x)=1+(1/(N:ℂ))*((∫u in Iic x,density L N y u)-
      Complex.exp (-(N:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L N y u)) := by
  have hr : line y x∈domain (cutoff L N) := by simpa only [domain,mem_setOf_eq,line_re] using hx
  rw [envelope_equation hL hN hr]
  congr 1
  have hdi := past_densities_integrable hL hN y hx
  have hi := (past_integrable_iff (density L N y) x).mpr (integrableOn_Iic_iff_integrableOn_Iio.mp hdi.1)
  have hw := (past_integrable_iff (weightedDensity L N y) x).mpr (integrableOn_Iic_iff_integrableOn_Iio.mp hdi.2)
  have hr0 : (line y x).re<0 := by
    have ha := cutoff_ge_one L N
    rw [line_re];linarith
  unfold action
  calc
    _ = ∫t in Ioi 0,(1/(N:ℂ))*(density L N y (x-t)-
        Complex.exp (-(N:ℂ)*phase (line y x))*weightedDensity L N y (x-t)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [kernel,damping_phase_ratio N hr0 (le_of_lt ht),density,weightedDensity,density,←line_shift]
      simp only [div_eq_mul_inv,neg_mul,Complex.exp_neg]
      ring
    _ = (1/(N:ℂ))*((∫t in Ioi 0,density L N y (x-t))-
        Complex.exp (-(N:ℂ)*phase (line y x))*(∫t in Ioi 0,weightedDensity L N y (x-t))) := by
      rw [integral_const_mul,integral_sub hi (hw.const_mul _),integral_const_mul]
    _ = _ := by rw [past_integral,past_integral]

theorem phase_horizontal_hasDeriv {y x : ℝ} (hx : x<0) :
    HasDerivAt (fun x : ℝ=>phase (line y x)) ((line y x)/(line y x-1)) x := by
  have hd := ((phase_hasDeriv (r:=line y x) (by simpa using hx)).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).add_const ((y:ℂ)*Complex.I))).comp_ofReal
  simpa only [line,one_mul,mul_one] using hd

theorem line_flux_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L N) :
    HasDerivAt (lineFlux L N y)
      (density L N y x-(N:ℂ)*((line y x)/(line y x-1))*lineFlux L N y x) x := by
  have ha := cutoff_ge_one L N
  have hp := phase_horizontal_hasDeriv (y:=y) (by linarith : x<0)
  have hE := (hp.const_mul (-(N:ℂ))).cexp
  have hW := horizontal_primitive_hasDeriv (weighted_density_continuousOn hL hN y)
    (fun u hu=>(past_densities_integrable hL hN y hu).2) hx
  have hd := hE.mul hW
  apply hd.congr_deriv
  have hc : Complex.exp (-(N:ℂ)*phase (line y x))*Complex.exp ((N:ℂ)*phase (line y x))=1 := by
    rw [neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  simp only [weightedDensity,lineFlux] at *
  simp only [mul_assoc,←mul_assoc,hc,one_mul]
  ring

theorem envelope_horizontal_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    (y : ℝ) {x : ℝ} (hx : x< -cutoff L N) :
    HasDerivAt (fun x : ℝ=>envelope L N (line y x))
      (((line y x)/(line y x-1))*lineFlux L N y x) x := by
  have ha := cutoff_ge_one L N
  have hp := phase_horizontal_hasDeriv (y:=y) (by linarith : x<0)
  have hE := (hp.const_mul (-(N:ℂ))).cexp
  have hG := horizontal_primitive_hasDeriv (density_continuousOn hL hN y)
    (fun u hu=>(past_densities_integrable hL hN y hu).1) hx
  have hW := horizontal_primitive_hasDeriv (weighted_density_continuousOn hL hN y)
    (fun u hu=>(past_densities_integrable hL hN y hu).2) hx
  have hd := ((hG.sub (hE.mul hW)).const_mul (1/(N:ℂ))).const_add 1
  have he : (fun x : ℝ=>envelope L N (line y x)) =ᶠ[𝓝 x]
      (fun x=>1+(1/(N:ℂ))*((∫u in Iic x,density L N y u)-
        Complex.exp (-(N:ℂ)*phase (line y x))*(∫u in Iic x,weightedDensity L N y u))) := by
    filter_upwards [eventually_lt_nhds hx] with u hu
    exact envelope_horizontal_split hL hN y hu
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  have hc : Complex.exp (-(N:ℂ)*phase (line y x))*Complex.exp ((N:ℂ)*phase (line y x))=1 := by
    rw [neg_mul,Complex.exp_neg,inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [weightedDensity,lineFlux]
  simp only [←mul_assoc,hc,one_mul]
  have h1 : line y x-1≠0 := by
    intro hh
    have hh' := congrArg Complex.re hh
    simp only [sub_re,line_re,one_re,zero_re] at hh'
    linarith
  field_simp (disch := simp [hn,h1]) [hn,h1]
  ring

end RWZ.NegativeRadialJost
