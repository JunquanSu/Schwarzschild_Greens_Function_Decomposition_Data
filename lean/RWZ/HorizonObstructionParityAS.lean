import RWZ.HorizonObstructionParityBase
import RWZ.GeneralASWalkEvaluationKernelPolar

namespace RWZ.HorizonObstructionParity
open Set Filter Complex ExteriorJost
open scoped Topology

/-- Exact AS relation obtained from the continued RW finite state,NOT
from a generic parity ratio with zero denominator. -/
theorem actual_polar_AS_residue_identity (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    horizonModeCoefficient .polar ell (removableASIndex ell)*
      (ContinuedUP.incoming .polar ell hell ((removableASIndex ell:ℂ)/2)).value X=
        (ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*(specialXi (multipoleL ell) X:ℂ)) := by
  haveI := bank_lattice_neBot (removableASIndex ell)
  have h := (actual_incoming_residue .polar ell hell (removableASIndex ell)
    (removable_as_index_positive ell hell) X).mono_left (bank_le_lattice_punctured (removableASIndex ell) 1)
  have h0 := (continuous_fst.tendsto _).comp h
  have hl := wae_polar_incoming_residue ell hell (Or.inl rfl) X
  rw [wae_as_resonant ell] at hl
  have ht : Tendsto (fun s : ℂ => (s+(removableASIndex ell:ℂ)/2)*
      (ContinuedUP.incoming .polar ell hell s).value X)
      (𝓝[rayDampingDomain 1] (-(removableASIndex ell:ℂ)/2))
      (𝓝 ((ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*(specialXi (multipoleL ell) X:ℂ)))) := by
    simpa only [sub_neg_eq_add,neg_div] using hl
  have ht0 : Tendsto (fun s : ℂ => (s+(removableASIndex ell:ℂ)/2)*
      (ContinuedUP.incoming .polar ell hell s).value X)
      (𝓝[rayDampingDomain 1] (-(removableASIndex ell:ℂ)/2))
      (𝓝 (horizonModeCoefficient .polar ell (removableASIndex ell)*
        (ContinuedUP.incoming .polar ell hell ((removableASIndex ell:ℂ)/2)).value X)) := by
    simpa only [Function.comp_def,Prod.smul_mk,smul_eq_mul] using h0
  exact tendsto_nhds_unique ht0 ht

theorem actual_polar_AS_nonzero (ell : ℕ) (hell : 2≤ell) :
    horizonModeCoefficient .polar ell (removableASIndex ell)≠0 := by
  have h := actual_polar_AS_residue_identity ell hell 1
  have hn : (ghcActualCH ell:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ghc_actual_ch_negative ell hell).ne
  have hL := multipole_L_bound ell hell
  have hp : ((multipoleL ell+1:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx : (specialXi (multipoleL ell) 1:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (special_xi_positive hL 1).ne'
  have hquot := div_ne_zero hn (mul_ne_zero hp hx)
  intro hz
  rw [hz,zero_mul] at h
  exact hquot h.symm

end RWZ.HorizonObstructionParity
