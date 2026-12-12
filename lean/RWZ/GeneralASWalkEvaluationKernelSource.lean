import RWZ.GeneralASWalkEvaluationKernelRW
import RWZ.DarbouxGreen

namespace RWZ
open Set Filter GreenKernel
open scoped Topology

noncomputable def waeFiniteIN (ell : ℕ) (hell : 2≤ell) :
    ClassicalSolution (fun X => (waeAS ell)^2+(physicalRW (multipoleL ell) X:ℂ)) :=
  classicalOfState (by have := physical_rw_continuous (multipoleL ell); fun_prop)
    (chFiniteField (multipoleL ell) (removableASIndex ell))
    (fun X => by
      rw [funext (ghc_actual_in_basis ell hell)]
      exact (((ch_phi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt).add
        (((ch_psi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt).const_mul
          (ghcActualCH ell:ℂ))).differentiableAt.hasDerivAt)
    (fun X => by
      simpa only [waeAS,neg_sq] using ch_actual_field_equation (multipole_L_bound ell hell) _
        (removable_as_index_positive ell hell) (removable_as_index_frequency ell) X)

noncomputable def waeFiniteUP (ell : ℕ) (hell : 2≤ell) :
    ClassicalSolution (fun X => (waeAS ell)^2+(physicalRW (multipoleL ell) X:ℂ)) :=
  classicalOfState (by have := physical_rw_continuous (multipoleL ell); fun_prop)
    (asOutgoingReal ell)
    (fun X => (as_outgoing_real_derivative ell hell X).differentiableAt.hasDerivAt)
    (fun X => by simpa only [waeAS,neg_sq] using as_outgoing_real_equation ell hell X)

theorem wae_finite_denominator (ell : ℕ) (hell : 2≤ell) :
    denominator (waeFiniteIN ell hell) (waeFiniteUP ell hell)=(ghcActualW ell:ℂ) := by
  change wronskian (chFiniteField (multipoleL ell) (removableASIndex ell) 0)
    (deriv (chFiniteField (multipoleL ell) (removableASIndex ell)) 0)
    (asOutgoingReal ell 0) (deriv (asOutgoingReal ell) 0)=_
  have h := ghc_actual_wronskian ell hell (σ:=1) (Or.inl rfl) 0
  rw [as_outgoing_actual_global_state ell hell (Or.inl rfl) 0] at h
  exact h

theorem wae_rw_source_kernel (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    waeRWValue ell X Y=radialKernel (waeFiniteIN ell hell) (waeFiniteUP ell hell) X Y := by
  change _=(waeFiniteIN ell hell).value (min X Y)*(waeFiniteUP ell hell).value (max X Y)/
    denominator (waeFiniteIN ell hell) (waeFiniteUP ell hell)
  rw [wae_finite_denominator]
  rfl

/-- The actual common finite RW limit retains the physical +delta source. -/
theorem wae_rw_source_jump (ell : ℕ) (hell : 2≤ell) (Y : ℝ) :
    derivWithin (fun X => waeRWValue ell X Y) (Ici Y) Y-
      derivWithin (fun X => waeRWValue ell X Y) (Iic Y) Y=1 := by
  simp_rw [wae_rw_source_kernel ell hell]
  exact radialKernel_derivative_jump _ _
    (by rw [wae_finite_denominator]; exact Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell)) Y

theorem wae_rw_source_ode (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hXY : X≠Y) :
    deriv (deriv (fun Z => waeRWValue ell Z Y)) X=
      ((waeAS ell)^2+(physicalRW (multipoleL ell) X:ℂ))*waeRWValue ell X Y := by
  simp_rw [wae_rw_source_kernel ell hell]
  exact radialKernel_ode _ _ hXY

end RWZ
