import RWZ.GeneralASWalkEvaluationFullKernel
import Mathlib.Analysis.Analytic.Polynomial

namespace RWZ
open Polynomial

noncomputable def gsrNumerator (ell : ℕ) : Polynomial ℝ :=
  C ((removableASIndex ell:ℝ)*(multipoleL ell-2)^2)*
    (asOutgoingK (multipoleL ell-2) (removableASIndex ell)).comp (X-1)
noncomputable def gsrP (ell : ℕ) : Polynomial ℂ := (gsrNumerator ell).map Complex.ofRealHom
noncomputable def gsrK (ell : ℕ) : Polynomial ℂ :=
  (asOutgoingK (multipoleL ell-2) (removableASIndex ell)).map Complex.ofRealHom

/-- The actual frozen unit-UP envelope squared with its tortoise Jacobian.
No residue or outgoing normalization is stipulated by this definition. -/
noncomputable def gsrDensity (ell : ℕ) (r : ℂ) : ℂ :=
  Complex.exp ((removableASIndex ell:ℂ)*r)*r*(r-1)^(removableASIndex ell-1)*
    (asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹)^2

theorem gsr_p_center (ell : ℕ) (r : ℂ) :
    (gsrP ell).eval r=(((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ)*(gsrK ell).eval (r-1) := by
  simp [gsrP,gsrNumerator,gsrK,eval_map,eval₂_comp]

theorem gsr_density_scalar (N : ℕ) (hN : 0<N) (r t c k : ℂ) (hr : r≠0) (ht : t≠0) :
    r*t^(N-1)*(c*k/(r*t^N))^2=(c*k)^2/(r*t^(N+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  simp only [Nat.succ_sub_one,pow_succ]
  field_simp [hr,ht,pow_ne_zero _ ht]
  <;> ring

theorem gsr_density_rational (ell : ℕ) (hell : 2≤ell) {r : ℂ} (hr : r≠0) (h1 : r-1≠0) :
    gsrDensity ell r=Complex.exp ((removableASIndex ell:ℂ)*r)*(gsrP ell).eval r^2/
      (r*(r-1)^(removableASIndex ell+1)) := by
  rw [gsrDensity,as_outgoing_reflection _ _ (as_actual_index_ge_two ell hell) r hr h1,gsr_p_center]
  have hs := gsr_density_scalar (removableASIndex ell) (removable_as_index_positive ell hell)
    r (r-1) (((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ) ((gsrK ell).eval (r-1)) hr h1
  change _=Complex.exp ((removableASIndex ell:ℂ)*r)*
    (_*_)^2/(r*(r-1)^(removableASIndex ell+1))
  dsimp [gsrK] at hs ⊢
  convert congrArg (fun x : ℂ => Complex.exp ((removableASIndex ell:ℂ)*r)*x) hs using 1 <;> ring

noncomputable def gsrZeroRegular (ell : ℕ) (r : ℂ) : ℂ :=
  Complex.exp ((removableASIndex ell:ℂ)*r)*(gsrP ell).eval r^2/(r-1)^(removableASIndex ell+1)
noncomputable def gsrOneRegular (ell : ℕ) (t : ℂ) : ℂ :=
  Complex.exp (removableASIndex ell:ℂ)*
    ((((removableASIndex ell:ℝ)*(multipoleL ell-2)^2:ℝ):ℂ)^2)*
      Complex.exp ((removableASIndex ell:ℂ)*t)*(gsrK ell).eval t^2/(1+t)
noncomputable def gsrResidueZero (ell : ℕ) : ℂ := gsrZeroRegular ell 0
noncomputable def gsrResidueOne (ell : ℕ) : ℂ :=
  physicalTaylorCoeff (gsrOneRegular ell) (removableASIndex ell)

theorem gsr_zero_regular_analytic (ell : ℕ) : AnalyticAt ℂ (gsrZeroRegular ell) 0 := by
  apply AnalyticAt.div
  · apply AnalyticAt.mul
    · fun_prop
    · exact ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (gsrP ell)) 0 (Set.mem_univ _)).pow 2
  · fun_prop
  · simp

theorem gsr_one_regular_analytic (ell : ℕ) : AnalyticAt ℂ (gsrOneRegular ell) 0 := by
  apply AnalyticAt.div
  · apply AnalyticAt.mul
    · apply AnalyticAt.mul
      · exact analyticAt_const
      · fun_prop
    · exact ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (gsrK ell)) 0 (Set.mem_univ _)).pow 2
  · fun_prop
  · norm_num

theorem gsr_zero_regularization (ell : ℕ) (hell : 2≤ell) {r : ℂ} (hr : r≠0) (h1 : r-1≠0) :
    r*gsrDensity ell r=gsrZeroRegular ell r := by
  rw [gsr_density_rational ell hell hr h1,gsrZeroRegular]
  field_simp
  <;> ring

theorem gsr_one_regularization (ell : ℕ) (hell : 2≤ell) {t : ℂ} (ht : t≠0) (h1 : 1+t≠0) :
    t^(removableASIndex ell+1)*gsrDensity ell (1+t)=gsrOneRegular ell t := by
  rw [gsr_density_rational ell hell h1 (by simpa using ht),gsr_p_center]
  simp only [add_sub_cancel_left]
  rw [show (removableASIndex ell:ℂ)*(1+t)=(removableASIndex ell:ℂ)+(removableASIndex ell:ℂ)*t by ring,
    Complex.exp_add,gsrOneRegular]
  field_simp [ht,h1]
  <;> ring

end RWZ
