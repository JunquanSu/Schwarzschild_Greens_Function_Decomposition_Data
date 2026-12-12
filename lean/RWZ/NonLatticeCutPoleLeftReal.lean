import RWZ.NonLatticeCutPoleLeftState
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Complex
open NegativeRadialContinuation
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

theorem point_far (L : ℝ) (β : ℝ) {r : ℂ}
    (hr : r∈NegativeRadialJost.domain (Far.cutoff L β)) (t : ℝ) :
    point L β r t∈NegativeRadialJost.domain (Far.cutoff L β) := by
  let A := Far.cutoff L β
  let c := StaticInfinityComplex.clamp t
  have hc : 0≤c ∧ c≤1 := StaticInfinityComplex.clamp_bounds t
  have ha : anchor L β+A<0 := by dsimp [anchor,A];linarith
  have hb : r.re+A<0 := by have : r.re< -A := hr;linarith
  have he : (point L β r t).re+A=(1-c)*(anchor L β+A)+c*(r.re+A) := by
    simp only [point,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,zero_mul,sub_zero]
    dsimp [c]
    ring
  change (point L β r t).re< -A
  have hh : (point L β r t).re+A<0 := by
    rw [he]
    by_cases ht : c<1
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
        (mul_nonpos_of_nonneg_of_nonpos hc.1 hb.le)
    · have ht1 : c=1 := by linarith [hc.2]
      simpa only [ht1,sub_self,zero_mul,one_mul,zero_add] using hb
  linarith

theorem actual_real_far_state {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {x : ℝ} (hx : x< -Far.cutoff L β) :
    state L β (x:ℂ)=(Far.value L β (x:ℂ),Far.first L β (x:ℂ)) := by
  have ha := Far.cutoff_ge_one L β
  have hx0 : (x:ℂ)∈domain := by change x<0;linarith
  let z : ℝ→ℂ := fun t=>(anchor L β:ℂ)+(t:ℂ)*((x:ℂ)-(anchor L β:ℂ))
  let q : ℝ→RadialState := fun t=>(Far.value L β (z t),Far.first L β (z t))
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : point L β (x:ℂ) t=z t := by
    simp only [point,StaticInfinityComplex.clamp_of_mem ht,z]
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      z t∈NegativeRadialJost.domain (Far.cutoff L β) := by
    rw [←hp t ht]
    exact point_far L β (show (x:ℂ)∈NegativeRadialJost.domain (Far.cutoff L β) from hx) t
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt q (generator L β (x:ℂ) t (q t)) t := by
    have hc : HasDerivAt (fun v : ℂ=>(anchor L β:ℂ)+v*((x:ℂ)-(anchor L β:ℂ)))
        ((x:ℂ)-(anchor L β:ℂ)) (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const ((x:ℂ)-(anchor L β:ℂ))).const_add (anchor L β:ℂ)
    have hv := ((Far.value_hasDeriv hL hβ (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hf := ((Far.first_hasDeriv hL hβ (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hd := hv.prodMk hf
    apply hd.congr_deriv
    simp only [generator,ContinuousLinearMap.smul_apply,radial_generator_apply,hp t ht,q,
      Prod.smul_mk,smul_eq_mul]
    apply Prod.ext <;> dsimp <;> ring
  have h0 : stateAt L β (x:ℂ) 0=q 0 := by
    simp [stateAt_initial,q,z,initialState]
  have he := interval_linear_unique (generator_continuous L β hx0)
    (fun t _=>stateAt_hasDeriv L β hx0 t) hq h0 (show (1:ℝ)∈Icc 0 1 by norm_num)
  simpa only [state,q,z,Complex.ofReal_one,one_mul,add_sub_cancel] using he

end RWZ.NonLatticeCutPole.Left
