import RWZ.QNMPairedSurvivorModelRate
import RWZ.QNMPairedSurvivorTerm

namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- Generic stability only. The physical wrapper separately proves its
actual remainder; it will never take that desired bound as an input. -/
theorem half_order_error_lower {n : ℕ} {u b : ℂ} {a C : ℝ}
    (ha : 0<a) (hC : 0≤C) (hb : a≤‖b‖)
    (hlarge : 2*C≤a*Real.sqrt (realCenter n))
    (he : ‖u-b*eps n‖≤C/realCenter n) :
    a/(2*Real.sqrt (realCenter n))≤‖u‖ := by
  have hl : a/Real.sqrt (realCenter n)≤‖b*eps n‖ := by
    rw [norm_mul,eps_norm]
    exact (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)).trans_eq (by ring)
  apply PolarQNMPaired.half_order_stability_instrument
    (w:=(-1:ℂ)) (v:=b*eps n) (by norm_num) (realCenter_pos n) ha hC hlarge
    (by simpa only [neg_one_mul,sub_eq_add_neg] using he) hl

/-- Automatic cutoff for the precise half-order remainder comparison. -/
theorem half_order_cutoff (ell : ℕ) {a C : ℝ} (ha : 0<a) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →1≤realCenter n ∧2*C≤a*Real.sqrt (realCenter n) := by
  obtain ⟨N0,hcut⟩ := index_cutoff ell 1 (C/a)
  refine ⟨N0,?_⟩
  intro n hn
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr (realCenter_pos n))).mp (hcut n hn).2.2.2
  have hh := (div_le_iff₀ ha).mp h
  refine ⟨(hcut n hn).2.2.1,?_⟩
  nlinarith [mul_pos ha (Real.sqrt_pos.mpr (realCenter_pos n))]

end RWZ.QNMPairedSurvivor
