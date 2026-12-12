import RWZ.NegativeRadialContinuationState
import Mathlib.Analysis.ODE.Gronwall

namespace RWZ.NegativeRadialContinuation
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

theorem point_far (L : ℝ) (N : ℕ) {r : ℂ}
    (hr : r∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N)) (t : ℝ) :
    point L N r t∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N) := by
  let A := NegativeRadialJost.cutoff L N
  let c := StaticInfinityComplex.clamp t
  have hc : 0≤c ∧ c≤1 := StaticInfinityComplex.clamp_bounds t
  have ha : anchor L N+A<0 := by dsimp [anchor,A];linarith
  have hb : r.re+A<0 := by have : r.re< -A := hr;linarith
  have he : (point L N r t).re+A=(1-c)*(anchor L N+A)+c*(r.re+A) := by
    simp only [point,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,zero_mul,sub_zero]
    dsimp [c]
    ring
  change (point L N r t).re< -A
  have hh : (point L N r t).re+A<0 := by
    rw [he]
    by_cases ht : c<1
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
        (mul_nonpos_of_nonneg_of_nonpos hc.1 hb.le)
    · have ht1 : c=1 := by linarith [hc.2]
      simpa only [ht1,sub_self,zero_mul,one_mul,zero_add] using hb
  linarith

theorem actual_real_far_state {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {x : ℝ} (hx : x< -NegativeRadialJost.cutoff L N) :
    state L N (x:ℂ)=(NegativeRadialJost.value L N (x:ℂ),NegativeRadialJost.first L N (x:ℂ)) := by
  have ha := NegativeRadialJost.cutoff_ge_one L N
  have hx0 : (x:ℂ)∈domain := by change x<0;linarith
  let z : ℝ→ℂ := fun t=>(anchor L N:ℂ)+(t:ℂ)*((x:ℂ)-(anchor L N:ℂ))
  let q : ℝ→RadialState := fun t=>(NegativeRadialJost.value L N (z t),NegativeRadialJost.first L N (z t))
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : point L N (x:ℂ) t=z t := by
    simp only [point,StaticInfinityComplex.clamp_of_mem ht,z]
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      z t∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N) := by
    rw [←hp t ht]
    exact point_far L N (show (x:ℂ)∈NegativeRadialJost.domain (NegativeRadialJost.cutoff L N) from hx) t
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt q (generator L N (x:ℂ) t (q t)) t := by
    have hc : HasDerivAt (fun v : ℂ=>(anchor L N:ℂ)+v*((x:ℂ)-(anchor L N:ℂ)))
        ((x:ℂ)-(anchor L N:ℂ)) (t:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id (t:ℂ)).mul_const ((x:ℂ)-(anchor L N:ℂ))).const_add (anchor L N:ℂ)
    have hv := ((NegativeRadialJost.value_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hf := ((NegativeRadialJost.first_hasDeriv hL hN (hz t ht)).comp (t:ℂ) hc).comp_ofReal
    have hd := hv.prodMk hf
    apply hd.congr_deriv
    simp only [generator,ContinuousLinearMap.smul_apply,radial_generator_apply,hp t ht,q,
      Prod.smul_mk,smul_eq_mul]
    apply Prod.ext <;> dsimp <;> ring
  have h0 : stateAt L N (x:ℂ) 0=q 0 := by
    simp [stateAt_initial,q,z,initialState]
  have he := interval_linear_unique (generator_continuous L N hx0)
    (fun t _=>stateAt_hasDeriv L N hx0 t) hq h0 (show (1:ℝ)∈Icc 0 1 by norm_num)
  simpa only [state,q,z,Complex.ofReal_one,one_mul,add_sub_cancel] using he

end RWZ.NegativeRadialContinuation
