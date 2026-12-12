import RWZ.ExteriorParityUHP

namespace RWZ
open Set Filter Complex ExteriorJost
open scoped Topology
set_option maxHeartbeats 2000000

theorem exterior_parity_strict_outgoing (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 < X) {s : ℂ}
    (hd : 0 < (damping s σ).re) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*outgoingJost .polar ell X σ s 0 =
      outgoingPrime .axial ell X σ s 0+physicalDarbouxU (multipoleL ell) X*outgoingJost .axial ell X σ s 0 ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*outgoingPrime .polar ell X σ s 0 =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        outgoingJost .axial ell X σ s 0+physicalDarbouxU (multipoleL ell) X*outgoingPrime .axial ell X σ s 0 := by
  have hr := outgoing_parameter_holomorphic .axial ell hell hX hσ 0
  have hz := outgoing_parameter_holomorphic .polar ell hell hX hσ 0
  have hover (v : ℂ) (hv : v ∈ rayDampingDomain σ) (hvr : 0 < v.re) :=
    exterior_parity_up_overlap ell hell hσ hvr hv hX
  have hover' (v : ℂ) (hv : v ∈ rayDampingDomain σ) (hvr : 0 < v.re) :
      (((darbouxGamma (multipoleL ell):ℂ)-v)*outgoingJost .polar ell X σ v 0 =
        outgoingPrime .axial ell X σ v 0+physicalDarbouxU (multipoleL ell) X*outgoingJost .axial ell X σ v 0) ∧
      (((darbouxGamma (multipoleL ell):ℂ)-v)*outgoingPrime .polar ell X σ v 0 =
        (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+v^2)*
          outgoingJost .axial ell X σ v 0+physicalDarbouxU (multipoleL ell) X*outgoingPrime .axial ell X σ v 0) := by
    have hR := cut_reality_right_ray_state .axial ell hell hσ
      (positive_parameter_nonresonant v hvr).1 hv.le hX
    have hZ := cut_reality_right_ray_state .polar ell hell hσ
      (positive_parameter_nonresonant v hvr).1 hv.le hX
    simpa only [hR.1,hR.2,hZ.1,hZ.2] using hover v hv hvr
  constructor
  · apply exterior_parity_identity hσ
      (fun v hv => (analyticAt_const.sub analyticAt_id).mul (hz.1 v hv))
      (fun v hv => (hr.2 v hv).add (analyticAt_const.mul (hr.1 v hv)))
      (fun v hv hvr => (hover' v hv hvr).1) hd
  · apply exterior_parity_identity hσ
      (fun v hv => (analyticAt_const.sub analyticAt_id).mul (hz.2 v hv))
      (fun v hv => ((analyticAt_const.add (analyticAt_id.pow 2)).mul (hr.1 v hv)).add
        (analyticAt_const.mul (hr.2 v hv)))
      (fun v hv hvr => (hover' v hv hvr).2) hd

/-- Both rows on the nonzero CLOSED bank, including s=gamma, by actual
closed continuity along a nonvacuous strict-damping sequence. -/
theorem exterior_parity_closed_outgoing (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 < X) {s : ℂ}
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*outgoingJost .polar ell X σ s 0 =
      outgoingPrime .axial ell X σ s 0+physicalDarbouxU (multipoleL ell) X*outgoingJost .axial ell X σ s 0 ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*outgoingPrime .polar ell X σ s 0 =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        outgoingJost .axial ell X σ s 0+physicalDarbouxU (multipoleL ell) X*outgoingPrime .axial ell X σ s 0 := by
  have hr := actual_state_approach_limit .axial ell hell (σ:=σ) (s:=s) hX hσ hs hd 0
  have hz := actual_state_approach_limit .polar ell hell (σ:=σ) (s:=s) hX hσ hs hd 0
  have hr0 : Tendsto (fun n => outgoingJost .axial ell X σ (strictApproach σ s n) 0) atTop
      (𝓝 (outgoingJost .axial ell X σ s 0)) := (continuous_fst.tendsto _).comp hr
  have hr1 : Tendsto (fun n => outgoingPrime .axial ell X σ (strictApproach σ s n) 0) atTop
      (𝓝 (outgoingPrime .axial ell X σ s 0)) := (continuous_snd.tendsto _).comp hr
  have hz0 : Tendsto (fun n => outgoingJost .polar ell X σ (strictApproach σ s n) 0) atTop
      (𝓝 (outgoingJost .polar ell X σ s 0)) := (continuous_fst.tendsto _).comp hz
  have hz1 : Tendsto (fun n => outgoingPrime .polar ell X σ (strictApproach σ s n) 0) atTop
      (𝓝 (outgoingPrime .polar ell X σ s 0)) := (continuous_snd.tendsto _).comp hz
  have ha := strict_approach_tendsto σ s
  have he (n : ℕ) := exterior_parity_strict_outgoing ell hell hσ hX (strict_approach_mem hσ hd n)
  have hfactor := (tendsto_const_nhds (x:=(darbouxGamma (multipoleL ell):ℂ))).sub ha
  constructor
  · have hl := hfactor.mul hz0
    have hl' := hl.congr' (Eventually.of_forall (fun n => (he n).1))
    have hb := hr1.add (hr0.const_mul (physicalDarbouxU (multipoleL ell) X))
    exact tendsto_nhds_unique hl' hb
  · have hl := hfactor.mul hz1
    have hl' := hl.congr' (Eventually.of_forall (fun n => (he n).2))
    have hcoeff := (tendsto_const_nhds
      (x:=physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2)).add (ha.pow 2)
    have hb := (hcoeff.mul hr0).add (hr1.const_mul (physicalDarbouxU (multipoleL ell) X))
    exact tendsto_nhds_unique hl' hb

theorem exterior_parity_closed_state (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {X : ℝ} (hX : 0 < X) {s : ℂ}
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) :
    ((darbouxGamma (multipoleL ell):ℂ)-s)*RightJost.value .polar ell σ s X =
      RightJost.first .axial ell σ s X+physicalDarbouxU (multipoleL ell) X*RightJost.value .axial ell σ s X ∧
    ((darbouxGamma (multipoleL ell):ℂ)-s)*RightJost.first .polar ell σ s X =
      (physicalDarbouxU (multipoleL ell) X^2-(darbouxGamma (multipoleL ell):ℂ)^2+s^2)*
        RightJost.value .axial ell σ s X+physicalDarbouxU (multipoleL ell) X*RightJost.first .axial ell σ s X := by
  have hr := cut_reality_right_ray_state .axial ell hell hσ hs hd hX
  have hz := cut_reality_right_ray_state .polar ell hell hσ hs hd hX
  simpa only [hr.1,hr.2,hz.1,hz.2] using exterior_parity_closed_outgoing ell hell hσ hX hs hd

end RWZ
