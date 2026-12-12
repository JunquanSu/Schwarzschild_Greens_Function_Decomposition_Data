import RWZ.NonLatticeCutPoleChartsState

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Complex
open NegativeRadialCharts
open scoped Topology

private theorem interval_linear_unique {A : ℝ→RadialState→L[ℂ]RadialState}
    (hA : Continuous A) {f g : ℝ→RadialState}
    (hf : ∀t∈Icc (0:ℝ) 1,HasDerivAt f (A t (f t)) t)
    (hg : ∀t∈Icc (0:ℝ) 1,HasDerivAt g (A t (g t)) t) (h0 : f 0=g 0) :
    EqOn f g (Icc (0:ℝ) 1) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hA.norm.continuousOn
  let C : NNReal := ⟨max 0 K,le_max_left _ _⟩
  have hv (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : LipschitzOnWith C (A t) Set.univ := by
    have hb : ‖A t‖≤C := (hK ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩).trans (le_max_right _ _)
    exact ((A t).lipschitz.weaken (show ‖A t‖₊≤C from hb)).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right hv
    (fun t ht=>(hf t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(hf t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _=>mem_univ _)
    (fun t ht=>(hg t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(hg t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) (fun _ _=>mem_univ _) h0


theorem actual_left_state {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    state L β upper r=(Left.value L β r,Left.first L β r) := by
  let z : ℝ→ℂ := fun t=>anchor upper+(t:ℂ)*(r-anchor upper)
  let q : ℝ→RadialState := fun t=>(Left.value L β (z t),Left.first L β (z t))
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : point upper r t=z t := by
    simp only [point,StaticInfinityComplex.clamp_of_mem ht,z]
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : z t∈NegativeRadialContinuation.domain := by
    rw [←hp t ht]
    exact point_left hl t
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt q (generator L β upper r t (q t)) t := by
    have hc : HasDerivAt (fun v : ℂ=>anchor upper+v*(r-anchor upper)) (r-anchor upper) (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const (r-anchor upper)).const_add (anchor upper)
    have hv := ((Left.value_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hf := ((Left.first_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hd := hv.prodMk hf
    apply hd.congr_deriv
    simp only [generator,ContinuousLinearMap.smul_apply,Left.radial_generator_apply,
      hp t ht,q,Prod.smul_mk,smul_eq_mul]
    apply Prod.ext <;> dsimp <;> ring
  have h0 : stateAt L β upper r 0=q 0 := by
    simp [stateAt_initial,q,z,initialState]
  have he := interval_linear_unique (generator_continuous L β hr)
    (fun t _=>stateAt_hasDeriv L β upper hr t) hq h0 (show (1:ℝ)∈Icc 0 1 by norm_num)
  simpa only [state,q,z,Complex.ofReal_one,one_mul,add_sub_cancel] using he

theorem actual_left_rows {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    value L β upper r=Left.value L β r ∧
    first L β upper r=Left.first L β r :=
  ⟨congrArg Prod.fst (actual_left_state hL hN hr hl),congrArg Prod.snd (actual_left_state hL hN hr hl)⟩

end RWZ.NonLatticeCutPole.Charts
