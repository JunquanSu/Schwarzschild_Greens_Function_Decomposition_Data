import RWZ.PhysicalQNMZerosActual

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

noncomputable def kPole (ell : ℕ) (hell : 2≤ell) (n : ℕ) : ℂ := I*sPole ell hell n

theorem sPole_eq_neg_I_kPole (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    sPole ell hell n=-I*kPole ell hell n := by
  unfold kPole
  rw [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]

theorem actual_incidence_analytic_root_disk (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    AnalyticOnNhd ℂ (PhysicalIncidence.Ainc .axial ell hell 1)
      (closedBall (PhysicalQNM.center n) radius) := by
  intro s hs
  exact PhysicalIncidence.Ainc_strict_analytic .axial ell hell (Or.inl rfl) s
    (center_disk_plus_bank n s hs).2.2.1

theorem actual_wronskian_analytic_root_disk (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    AnalyticOnNhd ℂ (ContinuedUP.fullW .axial ell hell 1)
      (closedBall (PhysicalQNM.center n) radius) := by
  intro s hs
  exact PhysicalIncidence.fullW_strict_analytic .axial ell hell (Or.inl rfl) s
    (center_disk_plus_bank n s hs).2.2.1

theorem actual_zero_equivalences (ell : ℕ) (hell : 2≤ell) (n : ℕ)
    (hR : PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n)
    {s : ℂ} (hs : s∈closedBall (PhysicalQNM.center n) radius) :
    (centeredFamily ell hell n s=0 ↔ PhysicalIncidence.Ainc .axial ell hell 1 s=0) ∧
    (PhysicalIncidence.Ainc .axial ell hell 1 s=0 ↔ ContinuedUP.fullW .axial ell hell 1 s=0) := by
  have hb := (center_disk_plus_bank n s hs).2.2.1
  exact ⟨actual_zero_dictionary ell hell n hR s hs,
    PhysicalIncidence.Ainc_zero_iff_fullW_zero .axial ell hell 1
      (((ContinuedUP.strict_subset_closed 1) hb).2)⟩

/-- Actual physical zeros, genuine bank and all nonzero normalizers. The
source sign is fixed by the existing physical W=-2s Ainc identity. -/
structure PhysicalRootFacts (ell : ℕ) (hell : 2≤ell) (n : ℕ) (C : ℝ) : Prop
    extends RootFacts ell hell n C where
  plus_bank : (sPole ell hell n).im<0
  physical_frequency_right : 0<(kPole ell hell n).re
  frequency_nonzero : sPole ell hell n≠0
  normalizer_lower : (1/3:ℝ)≤‖PhysicalIncidenceProjector.factor (sPole ell hell n)‖
  incidence_zero : PhysicalIncidence.Ainc .axial ell hell 1 (sPole ell hell n)=0
  incidence_simple : deriv (PhysicalIncidence.Ainc .axial ell hell 1) (sPole ell hell n)≠0
  wronskian_zero : ContinuedUP.fullW .axial ell hell 1 (sPole ell hell n)=0
  wronskian_simple : deriv (ContinuedUP.fullW .axial ell hell 1) (sPole ell hell n)≠0
  incidence_unique : ∀w∈closedBall (PhysicalQNM.center n) radius,
    PhysicalIncidence.Ainc .axial ell hell 1 w=0 → w=sPole ell hell n
  wronskian_unique : ∀w∈closedBall (PhysicalQNM.center n) radius,
    ContinuedUP.fullW .axial ell hell 1 w=0 → w=sPole ell hell n
  hat_derivative_normalization : deriv (centeredFamily ell hell n) (sPole ell hell n)=
    PhysicalIncidenceProjector.factor (sPole ell hell n)*
      deriv (PhysicalIncidence.Ainc .axial ell hell 1) (sPole ell hell n)
  source_derivative_normalization : deriv (ContinuedUP.fullW .axial ell hell 1) (sPole ell hell n)=
    (-2*sPole ell hell n)*deriv (PhysicalIncidence.Ainc .axial ell hell 1) (sPole ell hell n)

theorem root_physical_facts (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : RootFacts ell hell n C) : PhysicalRootFacts ell hell n C := by
  have hg := center_disk_plus_bank n (sPole ell hell n) hf.mem_disk
  have hs0 := ((ContinuedUP.strict_subset_closed 1) hg.2.2.1).2
  obtain ⟨hA,hAs,hW,hWs,hD,hWD⟩ := centered_simple_zero ell hell n
    hf.projector_admitted hf.mem_disk hf.zero hf.simple
  refine ⟨hf,hg.1,hg.2.1,hs0,center_disk_factor_bound n hf.mem_disk,
    hA,hAs,hW,hWs,?_,?_,hD,hWD⟩
  · intro w hw hAw
    exact hf.unique w hw ((actual_zero_equivalences ell hell n hf.projector_admitted hw).1.mpr hAw)
  · intro w hw hWw
    have he := actual_zero_equivalences ell hell n hf.projector_admitted hw
    exact hf.unique w hw (he.1.mpr (he.2.mpr hWw))

/-- Final actual physical root consumer: unique simple zeros of the actual
ordinary incidence and actual source W, with root/derivative rates, all
normalizers and the original sigma+ bank. No matching premise remains. -/
theorem actual_physical_qnm_zeros (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ, ∃C : ℝ, 0<C ∧ ∀n : ℕ, N0≤n → PhysicalRootFacts ell hell n C := by
  obtain ⟨N0,C,hC,hroots⟩ := actual_unique_simple_zeros ell hell
  exact ⟨N0,C,hC,fun n hn=>root_physical_facts ell hell n (hroots n hn)⟩

end RWZ.PhysicalQNMZeros
