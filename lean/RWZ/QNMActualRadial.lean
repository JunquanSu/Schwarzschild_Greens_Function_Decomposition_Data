import RWZ.QNMActualRadialGeometry

/-! AR1 actual radial preparation: same real finite propagator from the
actual returned collar, whole fixed-disk BOTH-row O(R^-1/2), fixed-X
holomorphy and actual plus-bank overlap. No physical QNM root, excitation,
inverse-incidence, Hhat/Ahat or full F6 conclusion is asserted. -/

namespace RWZ.QNMActualRadial
open Real Complex Set Filter Metric
open scoped Topology

/-- A fixed geometric height, independent of frequency and any fitted data. -/
noncomputable def fixedHeight : ℝ := max ExteriorCollar.farHeight (Real.pi+2)+1
noncomputable def fixedWeightedState (ell : ℕ) (a R : ℝ) (s : ℂ) (X : ℝ) :=
  weightedState ell a R fixedHeight s X

theorem actual_fixed_observer_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s=>fixedWeightedState ell a R s X) (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ,‖s+(R:ℂ)‖≤a → ‖fixedWeightedState ell a R s X-(1,-1)‖≤C/sqrt R :=
  actual_radial_ready ell hell ha (by unfold fixedHeight; linarith) hX

theorem actual_physical_positive_rows (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      0≤(ExteriorJost.damping s 1).re →
      ‖Complex.exp (s*(X:ℂ))*ContinuedUP.value .axial ell 1 s X-1‖≤C/sqrt R ∧
      ‖Complex.exp (s*(X:ℂ))*(ContinuedUP.first .axial ell 1 s X/s)+1‖≤C/sqrt R :=
  actual_plus_bank_rows ell hell ha (B:=fixedHeight) (by unfold fixedHeight; linarith) hX

end RWZ.QNMActualRadial
