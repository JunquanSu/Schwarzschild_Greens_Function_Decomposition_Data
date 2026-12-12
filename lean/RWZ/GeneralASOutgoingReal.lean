import RWZ.GeneralASOutgoingRadial

namespace RWZ
open Polynomial

theorem as_real_normalization_scalar (n b r a p k em en : ℝ)
    (hr : r≠0) (hp : p≠0) (ha : r-a≠0) :
    (em*en*p)*(n*b^2*k/(r*p))=n*b*(b*(r-a)/r*em)*(en*k/(r-a)) := by
  field_simp
  <;> ring

theorem as_outgoing_real_scalar (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    Real.exp (darbouxGamma (multipoleL ell)*X)*
      ((removableASIndex ell:ℝ)*(multipoleL ell-2)^2*
        (asOutgoingK (multipoleL ell-2) (removableASIndex ell)).eval (exteriorRho X-1)/
          (exteriorRho X*(exteriorRho X-1)^removableASIndex ell)) =
      (removableASIndex ell:ℝ)*(multipoleL ell-2)*specialXi (multipoleL ell) X*
        asOmega (multipoleL ell) (removableASIndex ell) (exteriorRho X) := by
  let L := multipoleL ell
  let N := removableASIndex ell
  have hL := multipole_L_bound ell hell
  have hr : exteriorRho X≠0 := by have := exterior_rho_gt_one X; linarith
  have h1 : exteriorRho X-1≠0 := by have := exterior_rho_gt_one X; linarith
  have ha : exteriorRho X≠asPole L := by have := exterior_rho_gt_one X; have := as_pole_negative hL; linarith
  have he : Real.exp (-darbouxGamma L*X)*Real.exp ((N:ℝ)*exteriorRho X)*
      (exteriorRho X-1)^N=Real.exp (darbouxGamma L*X) := by
    rw [mul_assoc,←as_exponential_tortoise N X,←Real.exp_add]
    congr 1
    rw [show (N:ℝ)=2*darbouxGamma L from removable_as_index_frequency ell]
    ring
  have hb : L-2≠0 := by linarith
  have hd : L-2+3*exteriorZ X=(L-2)*(exteriorRho X-asPole L)/exteriorRho X := by
    dsimp [exteriorZ,asPole]
    field_simp
    <;> ring
  change Real.exp (darbouxGamma L*X)*_= (N:ℝ)*(L-2)*specialXi L X*asOmega L N (exteriorRho X)
  rw [as_omega_k_formula hL N (as_actual_index_ge_two ell hell) (as_actual_index_relation ell) _ ha,
    specialXi,hd,←he]
  exact as_real_normalization_scalar (N:ℝ) (L-2) (exteriorRho X) (asPole L)
    ((exteriorRho X-1)^N) ((asOutgoingK (L-2) N).eval (exteriorRho X-1))
    (Real.exp (-darbouxGamma L*X)) (Real.exp ((N:ℝ)*exteriorRho X)) hr
    (pow_ne_zero _ h1) (sub_ne_zero.mpr ha)

theorem as_outgoing_field_real (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    asOutgoingU ell (X:ℂ)=
      (((removableASIndex ell:ℝ)*(multipoleL ell-2)*specialXi (multipoleL ell) X*
        asOmega (multipoleL ell) (removableASIndex ell) (exteriorRho X):ℝ):ℂ) := by
  rw [asOutgoingU,exterior_complex_real,
    as_outgoing_reflection_real _ _ (as_actual_index_ge_two ell hell) (exteriorRho X)
      (by have := exterior_rho_gt_one X; linarith) (by have := exterior_rho_gt_one X; linarith)]
  have he : Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*(X:ℂ))=
      (Real.exp (darbouxGamma (multipoleL ell)*X):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul]
  rw [he,←Complex.ofReal_mul,as_outgoing_real_scalar ell hell X]

noncomputable def asOutgoingReal (ell : ℕ) (X : ℝ) : ℂ :=
  (((removableASIndex ell:ℝ)*(multipoleL ell-2)*(multipoleL ell+1):ℝ):ℂ)*
    ((asOmega (multipoleL ell) (removableASIndex ell) 1:ℂ)*chPhi (multipoleL ell) X+
      chPsi (multipoleL ell) X)

theorem as_outgoing_real_reduction (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    asOutgoingU ell (X:ℂ)=asOutgoingReal ell X := by
  rw [as_outgoing_field_real ell hell X]
  have hq := as_integer_ell_actual_quadrature ell hell X
  have hd : ((multipoleL ell+1:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  dsimp [asOutgoingReal,chPsi,chPhi]
  rw [hq]
  push_cast
  push_cast at hd
  have hd' : (1:ℂ)+(multipoleL ell:ℂ) ≠ 0 := by simpa only [add_comm] using hd
  field_simp [hd,hd']
  <;> ring

theorem as_outgoing_real_derivative (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    HasDerivAt (asOutgoingReal ell)
      ((((removableASIndex ell:ℝ)*(multipoleL ell-2)*(multipoleL ell+1):ℝ):ℂ)*
        ((asOmega (multipoleL ell) (removableASIndex ell) 1:ℂ)*deriv (chPhi (multipoleL ell)) X+
          deriv (chPsi (multipoleL ell)) X)) X := by
  exact (((ch_phi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt.const_mul _).add
    (ch_psi_derivative (multipole_L_bound ell hell) X).differentiableAt.hasDerivAt).const_mul _

theorem as_outgoing_real_equation (ell : ℕ) (hell : 2≤ell) (X : ℝ) :
    HasDerivAt (deriv (asOutgoingReal ell))
      (((darbouxGamma (multipoleL ell):ℂ)^2+(physicalRW (multipoleL ell) X:ℂ))*asOutgoingReal ell X) X := by
  have hd : deriv (asOutgoingReal ell)=fun Y =>
      (((removableASIndex ell:ℝ)*(multipoleL ell-2)*(multipoleL ell+1):ℝ):ℂ)*
        ((asOmega (multipoleL ell) (removableASIndex ell) 1:ℂ)*deriv (chPhi (multipoleL ell)) Y+
          deriv (chPsi (multipoleL ell)) Y) := funext (fun Y => (as_outgoing_real_derivative ell hell Y).deriv)
  rw [hd]
  convert (((ch_phi_equation (multipole_L_bound ell hell) X).const_mul _).add
    (ch_psi_equation (multipole_L_bound ell hell) X)).const_mul _ using 1
  dsimp [asOutgoingReal]
  ring

end RWZ
