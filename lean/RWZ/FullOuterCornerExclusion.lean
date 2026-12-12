import RWZ.QNMExhaustionBanks
import RWZ.SpectralContourCompletionQNMGeometry
import RWZ.SpectralContourCompletionRectangleRegularity

namespace RWZ.FullOuterCorner
open Real Complex Set Filter Metric ExteriorJost ActualFiniteSpectralContour
open SpectralContourCompletion PhysicalQNMZeros PhysicalQNM
open scoped Topology ComplexConjugate

/-- Instrument for the actual spectral family. The exact norm-cutoff
fact is deliberately explicit here; the final physical facade will derive
it from the separately sealed selected-root geometry. -/
theorem strict_strip_sourceW_nonzero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (hcircle : ∀m n : ℕ,‖kPole ell hell n‖<goodRadius m ↔ n<m) :
    ∃A : ℝ,1≤A ∧ ∀(m : ℕ) (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) →
      k.im≤0 → 0<σ*k.re → -goodRadius m≤k.im →
      goodRadius m≤‖k‖ → A≤goodRadius m →
      ContinuedUP.fullW p ell hell σ (-I*k)≠0 := by
  obtain ⟨R0,N0,hR0,hz⟩ := QNMExhaustion.actual_RWZ_high_zero_exhaustion p ell hell
  refine ⟨R0,hR0,?_⟩
  intro m σ k hσ hi hr hdepth hnorm hlarge hw
  have hs : (-I*k).re≤0 := by simpa using hi
  have hd := (physical_bank_dictionary σ k).mpr hr
  have hn : R0≤‖-I*k‖ := by simpa only [norm_mul,norm_neg,norm_I,one_mul] using hlarge.trans hnorm
  obtain ⟨n,_hn,hfreq⟩ := (hz σ (-I*k) hσ hs hd hn).mp hw
  have heq : ‖k‖=‖kPole ell hell n‖ ∧ k.im=(sPole ell hell n).re := by
    rcases hfreq with ⟨_,he⟩|⟨_,he⟩
    · constructor
      · simpa only [kPole,norm_mul,norm_neg,norm_I,one_mul] using congrArg norm he
      · simpa [Complex.mul_re] using congrArg Complex.re he
    · constructor
      · simpa only [kPole,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_conj] using congrArg norm he
      · simpa [Complex.mul_re] using congrArg Complex.re he
  by_cases hnm : n<m
  · exact (not_lt_of_ge (heq.1 ▸ hnorm)) ((hcircle m n).mpr hnm)
  · have hcast : (m:ℝ)≤(n:ℝ) := by exact_mod_cast le_of_not_gt hnm
    have hc := (abs_le.mp (selected_coordinate_bounds ell hell n).1).2
    rw [heq.2] at hdepth
    unfold goodRadius at hdepth
    unfold realCenter at hc
    linarith [radius_clearance]

end RWZ.FullOuterCorner
