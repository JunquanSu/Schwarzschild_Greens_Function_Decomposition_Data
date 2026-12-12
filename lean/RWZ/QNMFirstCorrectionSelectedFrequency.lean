import RWZ.QNMFirstCorrectionSelectedRoot

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology

noncomputable def firstKShift (ell : ℕ) (R : ℝ) : ℂ :=
  -(1+I)*(alpha ell:ℂ)/(3*(π:ℂ)*(sqrt R:ℂ))

theorem first_shift_s_to_k (ell : ℕ) (R : ℝ) :
    I*firstRootShift ell R=firstKShift ell R := by
  unfold firstRootShift firstKShift
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [I_sq]
  ring

/-- Actual selected k=i*s frequency, including the exact first phase.
Same ordinary selected root family, not an extra assignment or fit. -/
theorem actual_selected_frequency_first (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ‖(kPole ell hell n-I*PhysicalQNM.center n)-firstKShift ell (realCenter n)‖≤C/realCenter n := by
  obtain ⟨N0,C,hC,hb⟩ := actual_selected_root_first ell hell
  refine ⟨N0,C,hC,?_⟩
  intro n hn
  have he : (kPole ell hell n-I*PhysicalQNM.center n)-firstKShift ell (realCenter n)=
      I*((sPole ell hell n-PhysicalQNM.center n)-firstRootShift ell (realCenter n)) := by
    rw [mul_sub,first_shift_s_to_k]
    unfold kPole
    ring
  rw [he,norm_mul,norm_I,one_mul]
  exact hb n hn

end RWZ.QNMFirstCorrection
