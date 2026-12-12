import RWZ.ExteriorCollarFrequencyOverlap

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex
open scoped Topology

/-- Nonzero zero-damping values are genuine physical bank limits.
The explicit frozen strictApproach fixes the frequency side. -/
theorem far_closed_bank_overlap (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1) (hB : farHeight < B)
    (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (hsd : s ∈ dampingDomain eta sig) (hs : s ≠ 0)
    (hd0 : 0 ≤ (ExteriorJost.damping s sig).re) :
    farJost p ell h B eta sig s 0 = ExteriorJost.outgoingJost p ell h sig s B ∧
    farPrime p ell h B eta sig s 0 = ExteriorJost.outgoingPrime p ell h sig s B := by
  have ha : RayAdmissible h B eta sig := ⟨by rwa [abs_of_pos hh],hB.le,heta,hsig⟩
  have hnew := far_parameter_holomorphic p ell hell ha 0
  have ht := ExteriorJost.strict_approach_tendsto sig s
  have hn := ((hnew.1 s hsd).continuousAt.prodMk (hnew.2 s hsd).continuousAt).tendsto.comp ht
  have ho := ExteriorJost.actual_state_approach_limit p ell hell hh hsig hs hd0 B
  have hmem : ∀ᶠ n in atTop, ExteriorJost.strictApproach sig s n ∈ dampingDomain eta sig :=
    ht.eventually ((damping_domain_open eta sig).mem_nhds hsd)
  have hid := far_bank_overlap p ell hell hh hh1 hB heta hsig
  have heq : (fun n => (farJost p ell h B eta sig (ExteriorJost.strictApproach sig s n) 0,
      farPrime p ell h B eta sig (ExteriorJost.strictApproach sig s n) 0)) =ᶠ[atTop]
      (fun n => (ExteriorJost.outgoingJost p ell h sig (ExteriorJost.strictApproach sig s n) B,
      ExteriorJost.outgoingPrime p ell h sig (ExteriorJost.strictApproach sig s n) B)) := by
    filter_upwards [hmem] with n hn
    have h0 : ExteriorJost.strictApproach sig s n ∈ dampingDomain 0 sig := by
      change 0 < (damping (ExteriorJost.strictApproach sig s n) 0 sig).re
      rw [damping_zero]
      exact ExteriorJost.strict_approach_mem hsig hd0 n
    exact Prod.ext (hid.1 ⟨hn,h0⟩) (hid.2 ⟨hn,h0⟩)
  have hp := tendsto_nhds_unique (hn.congr' heq) ho
  exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩

end RWZ.ExteriorCollar
