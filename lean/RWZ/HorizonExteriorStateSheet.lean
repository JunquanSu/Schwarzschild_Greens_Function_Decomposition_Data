import RWZ.HorizonExteriorStateInverse

/-! Principal-Log identity on the whole strip, including the ACTUAL
periodic horizon disk inverse restricted to this sheet. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_state_left_slit {X : ℂ} (hl : X.re<0)
    (hX : X∈horizonExteriorStateStrip) :
    physicalComplexRho (-Complex.exp X)-1∈Complex.slitPlane := by
  have hz : ‖-Complex.exp X‖<1 := by
    rw [norm_neg,Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hl
  let T := physicalLambertT (-Complex.exp X)
  have hf := physical_lambert_fixed (-Complex.exp X) hz
  have he : T=(-Complex.exp X)*Complex.exp (T-1) := hf.1
  have hExp : Complex.exp X∈Complex.slitPlane :=
    Complex.expPartialHomeomorph.map_source' hX
  by_contra hs
  change ¬ (0<(physicalComplexRho (-Complex.exp X)-1).re ∨
    (physicalComplexRho (-Complex.exp X)-1).im≠0) at hs
  push_neg at hs
  have hr : 0≤T.re := by simpa [physicalComplexRho,T] using hs.1
  have him : T.im=0 := by simpa [physicalComplexRho,T] using hs.2
  have hreal : T=(T.re:ℂ) := Complex.ext rfl (by simpa using him)
  have hn : Complex.exp (T-1)≠0 := Complex.exp_ne_zero _
  have hzreal : Complex.exp X=(-(T.re*Real.exp (1-T.re)):ℝ) := by
    have hh : Complex.exp X= -T*Complex.exp (1-T) := by
      calc
        _ = (-T)/Complex.exp (T-1) := by
          apply (eq_div_iff hn).mpr
          linear_combination he
        _ = -T*Complex.exp (1-T) := by
          rw [div_eq_mul_inv,←Complex.exp_neg]
          congr 2
          ring
    rw [hh,hreal]
    push_cast
    simp only [Complex.ofReal_re]
    ring
  rw [hzreal] at hExp
  change 0<(-(T.re*Real.exp (1-T.re)):ℝ) ∨ (0:ℝ)≠0 at hExp
  rcases hExp with hp|hi
  · have hh := mul_nonneg hr (Real.exp_pos (1-T.re)).le
    linarith
  · exact hi rfl

theorem horizon_exterior_state_left_log_inverse {X : ℂ} (hl : X.re<0)
    (hX : X∈horizonExteriorStateStrip) :
    exteriorComplexTortoise (physicalComplexRho (-Complex.exp X))=X := by
  have hz : ‖-Complex.exp X‖<1 := by
    rw [norm_neg,Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hl
  have hs := horizon_exterior_state_left_slit hl hX
  have hn : ‖physicalComplexRho (-Complex.exp X)-1‖≤1 := by
    simpa [physicalComplexRho] using ((physical_lambert_fixed (-Complex.exp X) hz).2.trans hz.le)
  have hb := horizon_exterior_radial_image_strip hs hn
  have hi := physical_complex_rho_inverse (-Complex.exp X) hz
  have he : Complex.exp (exteriorComplexTortoise (physicalComplexRho (-Complex.exp X)))=
      Complex.exp X := by
    rw [exteriorComplexTortoise,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hs)]
    calc
      _ = -((1-physicalComplexRho (-Complex.exp X))*Complex.exp (physicalComplexRho (-Complex.exp X))) := by ring
      _ = _ := by rw [hi]; ring
  have him : (exteriorComplexTortoise (physicalComplexRho (-Complex.exp X))).im=
      (physicalComplexRho (-Complex.exp X)-1).im+Complex.arg (physicalComplexRho (-Complex.exp X)-1) := by
    simp [exteriorComplexTortoise,Complex.log_im]
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [him]; exact hb.1)
    (by rw [him]; exact hb.2.le) hX.1 hX.2.le he

theorem horizon_exterior_state_inverse {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    horizonExteriorStateRho X-1∈Complex.slitPlane ∧
      exteriorComplexTortoise (horizonExteriorStateRho X)=X := by
  rcases lt_trichotomy X.re 0 with hl|he|hr
  · rw [horizon_exterior_state_rho_left hl]
    exact ⟨horizon_exterior_state_left_slit hl hX,horizon_exterior_state_left_log_inverse hl hX⟩
  · rw [horizon_exterior_state_rho_axis he]
    refine ⟨horizon_exterior_axis_radial_slit hX,?_⟩
    rw [horizon_exterior_axis_log_inverse hX]
    apply Complex.ext <;> simp [he]
  · rw [horizon_exterior_state_rho_right hr]
    exact exterior_complex_inverse X hr

end RWZ
