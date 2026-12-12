import RWZ.NegativeRadialChartsState
import Mathlib.Analysis.ODE.Gronwall

namespace RWZ.NegativeRadialCharts
open Set Filter Complex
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

theorem point_left {upper : Bool} {r : ℂ} (hr : r.re<0) (t : ℝ) : (point upper r t).re<0 := by
  let c := StaticInfinityComplex.clamp t
  have hc := StaticInfinityComplex.clamp_bounds t
  have ha := anchor_left upper
  have he : (point upper r t).re=(1-c)*(anchor upper).re+c*r.re := by
    simp only [point,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,zero_mul,sub_zero]
    dsimp [c]
    ring
  rw [he]
  by_cases ht : c<1
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
      (mul_nonpos_of_nonneg_of_nonpos hc.1 hr.le)
  · have ht1 : c=1 := by linarith [hc.2]
    simpa only [ht1,sub_self,zero_mul,one_mul,zero_add] using hr

/-- Both actual chart rows are the same constructed negative-radial field
on the entire left halfplane overlap, not only at the seed. -/
theorem actual_left_state {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    state L N upper r=(NegativeRadialContinuation.value L N r,NegativeRadialContinuation.first L N r) := by
  let z : ℝ→ℂ := fun t=>anchor upper+(t:ℂ)*(r-anchor upper)
  let q : ℝ→RadialState := fun t=>(NegativeRadialContinuation.value L N (z t),NegativeRadialContinuation.first L N (z t))
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : point upper r t=z t := by
    simp only [point,StaticInfinityComplex.clamp_of_mem ht,z]
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : z t∈NegativeRadialContinuation.domain := by
    rw [←hp t ht]
    exact point_left hl t
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt q (generator L N upper r t (q t)) t := by
    have hc : HasDerivAt (fun v : ℂ=>anchor upper+v*(r-anchor upper)) (r-anchor upper) (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const (r-anchor upper)).const_add (anchor upper)
    have hv := ((NegativeRadialContinuation.value_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hf := ((NegativeRadialContinuation.first_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hd := hv.prodMk hf
    apply hd.congr_deriv
    simp only [generator,ContinuousLinearMap.smul_apply,NegativeRadialContinuation.radial_generator_apply,
      hp t ht,q,Prod.smul_mk,smul_eq_mul]
    apply Prod.ext <;> dsimp <;> ring
  have h0 : stateAt L N upper r 0=q 0 := by
    simp [stateAt_initial,q,z,initialState]
  have he := interval_linear_unique (generator_continuous L N hr)
    (fun t _=>stateAt_hasDeriv L N upper hr t) hq h0 (show (1:ℝ)∈Icc 0 1 by norm_num)
  simpa only [state,q,z,Complex.ofReal_one,one_mul,add_sub_cancel] using he

theorem actual_left_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    value L N upper r=NegativeRadialContinuation.value L N r ∧
    first L N upper r=NegativeRadialContinuation.first L N r :=
  ⟨congrArg Prod.fst (actual_left_state hL hN hr hl),congrArg Prod.snd (actual_left_state hL hN hr hl)⟩

end RWZ.NegativeRadialCharts
