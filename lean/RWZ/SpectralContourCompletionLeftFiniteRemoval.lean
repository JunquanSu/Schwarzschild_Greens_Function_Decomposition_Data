import RWZ.SpectralContourCompletionLeftGeometry
import RWZ.SpectralContourCompletionLeftSimplePrincipal
import RWZ.SpectralContourRemovalFinite

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators ComplexConjugate

theorem left_pole_injective {η : ℝ} (hη : η≠0) : Function.Injective (leftPole η) := by
  intro N M he
  have hh := congrArg Complex.im he
  rw [(left_pole_coordinates η N).2,(left_pole_coordinates η M).2] at hh
  have hr : (N:ℝ)=(M:ℝ) := by
    apply mul_left_cancel₀ hη
    linarith
  exact_mod_cast hr

private theorem finite_indexed_simple_fill (s : Finset ℕ) (a : ℕ→ℂ)
    (ha : Function.Injective a) (f : ℂ→ℂ) (r : ℕ→ℂ) (Ω : Set ℂ)
    (hS : ∀N∈s,∃H : ℂ→ℂ,AnalyticAt ℂ H (a N) ∧
      ∀z : ℂ,z≠a N → f z=r N/(z-a N)+H z)
    (hA : ∀z∈Ω,z∉s.image a → AnalyticAt ℂ f z) :
    ∃g : ℂ→ℂ,AnalyticOnNhd ℂ g Ω ∧ ∀z : ℂ,z∉s.image a →
      g z=f z-∑N∈s,r N/(z-a N) := by
  classical
  let F := s.image a
  let idx := fun z : ℂ=>if hz : z∈F then (Finset.mem_image.mp hz).choose else 0
  have hi (z : ℂ) (hz : z∈F) : idx z∈s ∧ a (idx z)=z := by
    dsimp only [idx]
    rw [dif_pos hz]
    exact (Finset.mem_image.mp hz).choose_spec
  have hii (N : ℕ) (hN : N∈s) : idx (a N)=N :=
    ha (hi (a N) (Finset.mem_image.mpr ⟨N,hN,rfl⟩)).2
  let P := fun z w : ℂ=>r (idx z)/(w-z)
  let H := fun z : ℂ=>if hz : z∈F then (hS (idx z) (hi z hz).1).choose else (fun _=>0)
  have hH (z : ℂ) (hz : z∈F) : AnalyticAt ℂ (H z) z := by
    dsimp only [H]
    rw [dif_pos hz]
    simpa only [(hi z hz).2] using (hS (idx z) (hi z hz).1).choose_spec.1
  have hP (z : ℂ) (_hz : z∈F) (w : ℂ) (hw : w≠z) : AnalyticAt ℂ (P z) w :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw)
  have he (z : ℂ) (hz : z∈F) (w : ℂ) (hw : w≠z) : f w=P z w+H z w := by
    dsimp only [H]
    rw [dif_pos hz]
    simpa only [(hi z hz).2,P] using (hS (idx z) (hi z hz).1).choose_spec.2 w (by simpa only [(hi z hz).2] using hw)
  obtain ⟨g,hg,hge⟩ := SpectralContourRemoval.finite_analytic_removal f F Ω P H hH hP he hA
  refine ⟨g,hg,?_⟩
  intro z hz
  rw [hge z hz]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ hh=>ha hh)]
  apply Finset.sum_congr rfl
  intro N hN
  simp only [P,hii N hN]

/-- Automatic actual lower removal over the WHOLE nonzero finite-height
strip, with EVERY positive N<=m and its explicit physical coefficient.
No principal-part, source-W or residual-analyticity premise is supplied. -/
theorem actual_left_lower_finite_simple_removal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) :
    ∃g : ℂ→ℂ,AnalyticOnNhd ℂ g {k : ℂ|-goodRadius m≤k.im ∧ k.im≤0 ∧ k≠0} ∧
      ∀k : ℂ,k∉leftFinitePoles (-1) m →
        g k=leftDirectIntegrand p ell hell T X Y k-
          ∑N∈Finset.Icc 1 m,
            ((Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)/(k-leftPole (-1) N) := by
  apply finite_indexed_simple_fill (Finset.Icc 1 m) (leftPole (-1))
    (left_pole_injective (by norm_num)) (leftDirectIntegrand p ell hell T X Y)
  · intro N hN
    exact actual_left_direct_simple_principal p ell hell T X Y N (Finset.mem_Icc.mp hN).1
  · intro k hk hF
    exact actual_left_lower_off_lattice_analytic p ell hell T X Y m hk.2.2 hk.1 hk.2.1 hF

theorem actual_left_upper_finite_simple_removal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) :
    ∃g : ℂ→ℂ,AnalyticOnNhd ℂ g {k : ℂ|0≤k.im ∧ k.im≤goodRadius m ∧ k≠0} ∧
      ∀k : ℂ,k∉leftFinitePoles 1 m →
        g k=leftReflectedGerm p ell hell T X Y k-
          ∑N∈Finset.Icc 1 m,
            (-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))/(k-leftPole 1 N) := by
  apply finite_indexed_simple_fill (Finset.Icc 1 m) (leftPole 1)
    (left_pole_injective (by norm_num)) (leftReflectedGerm p ell hell T X Y)
  · intro N hN
    exact actual_left_reflected_simple_principal p ell hell T X Y N (Finset.mem_Icc.mp hN).1
  · intro k hk hF
    exact actual_left_upper_off_lattice_analytic p ell hell T X Y m hk.2.2 hk.1 hk.2.1 hF

end RWZ.SpectralContourCompletion
