import RWZ.CriticalExterior
import Mathlib.Topology.Compactness.Compact

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def criticalExteriorDomainPoint : ℂ := (π:ℂ)*Complex.I
noncomputable def criticalExteriorDomainApproach : Filter ℂ :=
  𝓝[exteriorRightHalfPlane] criticalExteriorDomainPoint

theorem critical_exterior_domain_re :
    Tendsto Complex.re criticalExteriorDomainApproach (𝓝 (0:ℝ)) := by
  simpa [criticalExteriorDomainApproach,criticalExteriorDomainPoint] using
    (Complex.continuous_re.tendsto criticalExteriorDomainPoint).mono_left
      (show criticalExteriorDomainApproach ≤ 𝓝 criticalExteriorDomainPoint from nhdsWithin_le_nhds)

theorem critical_exterior_domain_im :
    Tendsto Complex.im criticalExteriorDomainApproach (𝓝 π) := by
  simpa [criticalExteriorDomainApproach,criticalExteriorDomainPoint] using
    (Complex.continuous_im.tendsto criticalExteriorDomainPoint).mono_left
      (show criticalExteriorDomainApproach ≤ 𝓝 criticalExteriorDomainPoint from nhdsWithin_le_nhds)

theorem critical_exterior_domain_positive :
    ∀ᶠ X : ℂ in criticalExteriorDomainApproach, 0 < X.re := self_mem_nhdsWithin

/-- The actual principal-Log inverse supplies its upper height coordinates.
No inverse, root value, or asymptotic is an assumption. -/
theorem critical_exterior_domain_coordinates (X : ℂ) (hX : 0 < X.re) (hy : 0 < X.im) :
    (exteriorComplexRho X).im ∈ exteriorHeightInterval X.im ∧
      exteriorHeight X.im (exteriorComplexRho X).im = X.re ∧
      exteriorComplexRho X = exteriorPolarRho (exteriorComplexRho X).im
        (X.im-(exteriorComplexRho X).im) := by
  have hi := exterior_complex_inverse X hX
  exact exterior_upper_coordinates hy hi.1 (hi.2.trans (Complex.re_add_im X).symm)

/-- At a fixed interior radial height, the height function varies continuously
as the spatial imaginary part passes through pi, on both sides. -/
theorem critical_exterior_domain_height_continuous {c : ℝ} (hc : 0 < c) (hcπ : c < π) :
    ContinuousAt (fun y : ℝ => exteriorHeight y c) π := by
  have hs : Real.sin (π-c) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hid : ContinuousAt (fun y : ℝ => y-c) π := continuousAt_id.sub_const c
  have hcos : ContinuousAt (fun y : ℝ => Real.cos (y-c)) π := Real.continuous_cos.continuousAt.comp hid
  have hsin : ContinuousAt (fun y : ℝ => Real.sin (y-c)) π := Real.continuous_sin.continuousAt.comp hid
  have hq : ContinuousAt (fun y : ℝ => c/Real.sin (y-c)) π := continuousAt_const.div hsin hs
  have hquot : ContinuousAt (fun y : ℝ => c*Real.cos (y-c)/Real.sin (y-c)) π :=
    (continuousAt_const.mul hcos).div hsin hs
  have hlog : ContinuousAt (fun y : ℝ => Real.log (c/Real.sin (y-c))) π :=
    hq.log (div_ne_zero hc.ne' hs)
  exact (continuousAt_const.add hquot).add hlog

/-- The actual imaginary radial coordinate tends to zero along the WHOLE
right-halfplane approach to i*pi. The proof compares heights uniformly in y.
It does not reuse the already proved one-horizontal-axis radial limit. -/
theorem critical_exterior_domain_rho_im_zero :
    Tendsto (fun X : ℂ => (exteriorComplexRho X).im) criticalExteriorDomainApproach (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [critical_exterior_domain_positive,
      critical_exterior_domain_im.eventually (lt_mem_nhds pi_pos)] with X hX hy
    have hb := (exterior_height_interval (critical_exterior_domain_coordinates X hX hy).1).1
    linarith
  · intro b hb
    let c := min (b/2) (π/2)
    have hc : 0 < c := lt_min (by linarith) (by positivity)
    have hcb : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hcπ : c < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
    have hheight := critical_exterior_height_positive hc hcπ
    have ht : Tendsto (fun X : ℂ => exteriorHeight X.im c) criticalExteriorDomainApproach
        (𝓝 (exteriorHeight π c)) :=
      (critical_exterior_domain_height_continuous hc hcπ).tendsto.comp critical_exterior_domain_im
    have hl := ht.eventually (lt_mem_nhds (show exteriorHeight π c/2 < exteriorHeight π c by linarith))
    have hr := critical_exterior_domain_re.eventually_lt_const
      (show (0:ℝ) < exteriorHeight π c/2 by linarith)
    filter_upwards [critical_exterior_domain_positive,hl,hr,
      critical_exterior_domain_im.eventually (lt_mem_nhds hcπ),
      critical_exterior_domain_im.eventually_lt_const (show π < π+c by linarith)] with X hX hl hr hyl hyu
    have hy : 0 < X.im := hc.trans hyl
    have hi := critical_exterior_domain_coordinates X hX hy
    have hci : c ∈ exteriorHeightInterval X.im := ⟨max_lt hc (by linarith),hyl⟩
    have hless : (exteriorComplexRho X).im < c := by
      by_contra hn
      have hh := (exterior_height_strictMono X.im).monotoneOn hci hi.1 (not_lt.mp hn)
      rw [hi.2.1] at hh
      linarith
    exact hless.trans hcb

end RWZ
