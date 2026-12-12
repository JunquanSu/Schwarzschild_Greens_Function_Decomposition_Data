import RWZ.SpectralContourCompletionLatticeLoops
import RWZ.SpectralContourCompletionASDetour

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ExteriorJost
open scoped Topology

noncomputable def latticeArcDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (σ T X Y r θ : ℝ) : ℂ :=
  deriv (circleMap (latticeK N) r) θ •
    ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (latticeK N) r θ)

noncomputable def latticeBankArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (σ T X Y r : ℝ) : ℂ :=
  ∫ θ in (angleStart σ)..(angleEnd σ),latticeArcDensity p ell hell N σ T X Y r θ

/-- The final right/left semicircles use their genuine physical
ordinary banks. This does not relabel an arbitrary whole chart circle. -/
theorem actual_lattice_arc_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell) (N : ℕ)
    {σ r θ : ℝ} (hσ : σ=1 ∨ σ= -1) (hr : 0<r)
    (hθ : θ∈Ioo (angleStart σ) (angleEnd σ)) (T X Y : ℝ) :
    ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (latticeK N) r θ)=
      Complex.exp (-I*circleMap (latticeK N) r θ*(T:ℂ))*
        ContinuedUP.green p ell hell σ (-I*circleMap (latticeK N) r θ) X Y := by
  have hre : (circleMap (latticeK N) r θ).re=(circleMap (kStar ell) r θ).re := by
    simp [circleMap,latticeK,HorizonCutCancellation.latticePoint,kStar,waeAS,Complex.add_re,Complex.mul_re]
  have hs : circleMap (latticeK N) r θ∈kSide σ := by
    change 0<σ*(circleMap (latticeK N) r θ).re
    rw [hre]
    exact as_circle_side ell hσ hr hθ
  unfold ActualFiniteSpectralContour.integrand
  rw [ActualFiniteSpectralContour.bank_kernel_ordinary p ell hell hσ (k_side_frequency hs)]

theorem actual_nonAS_lattice_detour (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {N : ℕ} (hN : 0<N) (hAS : N≠removableASIndex ell) (T X Y : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => latticeArcDensity p ell hell N 1 T X Y r θ) volume
        (angleStart 1) (angleEnd 1) ∧
      IntervalIntegrable (fun θ => latticeArcDensity p ell hell N (-1) T X Y r θ) volume
        (angleStart (-1)) (angleEnd (-1))) ∧
    Tendsto (fun r : ℝ => latticeBankArc p ell hell N 1 T X Y r+
      latticeBankArc p ell hell N (-1) T X Y r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨dp,hdp,hp⟩,hlp⟩ := actual_nonAS_lattice_arcs p ell hell (Or.inl rfl) hN hAS T X Y (angleStart 1) (angleEnd 1)
  obtain ⟨⟨dm,hdm,hm⟩,hlm⟩ := actual_nonAS_lattice_arcs p ell hell (Or.inr rfl) hN hAS T X Y (angleStart (-1)) (angleEnd (-1))
  refine ⟨⟨min dp dm,lt_min hdp hdm,fun r hr hrr =>
    ⟨hp r hr (hrr.trans_le (min_le_left _ _)),hm r hr (hrr.trans_le (min_le_right _ _))⟩⟩,?_⟩
  simpa only [zero_add] using hlp.add hlm

theorem lattice_AS_arc_eq (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ T X Y r : ℝ) :
    latticeBankArc p ell hell (removableASIndex ell) σ T X Y r=asBankArc p ell hell σ T X Y r := by
  unfold latticeBankArc latticeArcDensity asBankArc asArcDensity latticeK kStar
  have hpoint : HorizonCutCancellation.latticePoint (removableASIndex ell)=waeAS ell :=
    (wae_as_resonant ell).symm
  rw [hpoint]

/-- All positive horizon-lattice detours are now evaluated for the
ACTUAL full Green. Non-AS vanishes; AS keeps the genuine polar term.
No conclusion about nonlattice ordinary W zeros follows. -/
theorem actual_lattice_detour_classification (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (T X Y : ℝ) :
    Tendsto (fun r : ℝ => latticeBankArc p ell hell N 1 T X Y r+
      latticeBankArc p ell hell N (-1) T X Y r) (𝓝[>] 0)
      (𝓝 (if N=removableASIndex ell then
        -2*(Real.pi:ℂ)*Complex.exp (waeAS ell*(T:ℂ))*asResidueS p ell X Y else 0)) := by
  by_cases hAS : N=removableASIndex ell
  · subst N
    simpa only [if_pos rfl,lattice_AS_arc_eq] using (actual_as_exclusion_detour p ell hell T X Y).2
  · simpa only [if_neg hAS] using (actual_nonAS_lattice_detour p ell hell hN hAS T X Y).2

end RWZ.SpectralContourCompletion
