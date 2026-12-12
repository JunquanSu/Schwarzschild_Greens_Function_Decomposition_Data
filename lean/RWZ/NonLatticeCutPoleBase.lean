import RWZ.OriginRadialLog
import RWZ.HorizonExteriorBridge
import RWZ.NIADensityBanks
import RWZ.NegativeRadialEnergyFlux

namespace RWZ.NonLatticeCutPole
open Set Filter Complex ExteriorJost
open scoped Topology ComplexConjugate

/-- Natural spectral domain: twice the positive real cut parameter is not
an integer horizon lattice index. This contains no desired pole conclusion. -/
def NonLattice (v : ℝ) : Prop := ∀n : ℕ,(n:ℝ)≠2*v
noncomputable def frequency (v : ℝ) : ℂ := -(v:ℂ)

theorem actual_frequency_nonzero {v : ℝ} (hv : 0<v) : frequency v≠0 :=
  neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hv.ne')

theorem actual_horizon_nonresonant {v : ℝ} (hn : NonLattice v) : HorizonNonresonant (frequency v) := by
  intro m _ hm
  have he := congrArg Complex.re hm
  norm_num [frequency,Complex.mul_re] at he
  exact hn m (by linarith)

/-- The exact generic actual logarithmic obstruction is nonzero at every
positive nonlattice cut parameter; no lattice asymptotic is substituted. -/
theorem actual_origin_log_nonzero (ell : ℕ) (hell : 2≤ell) {v : ℝ} (hv : 0<v) (hn : NonLattice v) :
    miracleJet (OriginRadialLog.regularizer (multipoleL ell) (v:ℂ)) 4≠0 := by
  intro hz
  have he := (OriginRadialLog.actual_log_zero_iff (multipole_L_bound ell hell) hv).mp hz
  have hAS := removable_as_index_frequency ell
  exact hn (removableASIndex ell) (by linarith)

/-- Actual source-W conjugacy at the same ordinary negative real
frequency, including the H(-v) column (not the positive companion). -/
theorem actual_fullW_conjugate (p : Parity) (ell : ℕ) (hell : 2≤ell) {v : ℝ} (hv : 0<v) :
    ContinuedUP.fullW p ell hell (-1) (frequency v)=
      conj (ContinuedUP.fullW p ell hell 1 (frequency v)) := by
  have hh : conj ((ContinuedUP.incoming p ell hell (frequency v)).value 0)=
      (ContinuedUP.incoming p ell hell (frequency v)).value 0 ∧
      conj (deriv (ContinuedUP.incoming p ell hell (frequency v)).value 0)=
      deriv (ContinuedUP.incoming p ell hell (frequency v)).value 0 := by
    have he : ((-v:ℝ):ℂ)=frequency v := by simp [frequency]
    have hh0 := nia_density_horizon_real p ell hell (-v) 0
    rw [he] at hh0
    exact hh0
  have hu := nia_density_real_up_banks p ell hell hv 0
  rw [ContinuedUP.fullW_at _ _ _ _ _ 0,ContinuedUP.fullW_at p ell hell 1 _ 0]
  unfold RWZ.wronskian
  rw [map_sub,map_mul,map_mul,hh.1,hh.2]
  simp only [frequency,hu.1,hu.2]

theorem actual_both_fullW_zero_of_plus_zero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hW : ContinuedUP.fullW p ell hell 1 (frequency v)=0) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) : ContinuedUP.fullW p ell hell σ (frequency v)=0 := by
  rcases hσ with rfl|rfl
  · exact hW
  · rw [actual_fullW_conjugate p ell hell hv,hW,map_zero]

end RWZ.NonLatticeCutPole
