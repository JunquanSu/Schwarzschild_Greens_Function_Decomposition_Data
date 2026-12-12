import RWZ.SphericalVolterraPrimitiveEuler
import RWZ.SphericalVolterraPrimitivePolynomial

namespace RWZ.SphericalVolterraPrimitive
open Complex Set Filter
open scoped Topology

noncomputable def quotient (ell : ℕ) (w : ℂ) : ℂ := n ell w/m ell w-1
noncomputable def inverseSquare (ell : ℕ) (w : ℂ) : ℂ := C ell/(m ell w)^2

theorem quotient_analytic (ell : ℕ) : AnalyticAt ℂ (quotient ell) 0 :=
  ((n_analytic ell 0).div (m_analytic ell 0) (m_zero_nonzero ell)).sub analyticAt_const

theorem inverse_square_analytic (ell : ℕ) : AnalyticAt ℂ (inverseSquare ell) 0 :=
  analyticAt_const.div ((m_analytic ell 0).pow 2) (pow_ne_zero _ (m_zero_nonzero ell))

theorem quotient_zero (ell : ℕ) : quotient ell 0=0 := by
  simp only [quotient,n_zero_eq_m,div_self (m_zero_nonzero ell),sub_self]

theorem quotient_derivative (ell : ℕ) :
    deriv (quotient ell)=ᶠ[𝓝 (0:ℂ)] fun w => w^(2*ell)*inverseSquare ell w := by
  have hm := (m_analytic ell 0).continuousAt.eventually_ne (m_zero_nonzero ell)
  filter_upwards [hm] with w hw
  have hd := ((n_hasDerivAt ell w).div (m_hasDerivAt ell w) hw).sub_const 1
  change deriv (fun w => n ell w/m ell w-1) w=_
  rw [hd.deriv]
  change (nFirst ell w*m ell w-n ell w*mFirst ell w)/(m ell w)^2=
    w^(2*ell)*(C ell/(m ell w)^2)
  rw [mul_comm (nFirst ell w),normalized_wronskian]
  ring

theorem inverse_square_derivative_zero (ell : ℕ) (hell : 1≤ell) :
    deriv (inverseSquare ell) 0=0 := by
  have hd := (hasDerivAt_const (0:ℂ) (C ell)).div
    ((m_hasDerivAt ell 0).pow 2) (pow_ne_zero _ (m_zero_nonzero ell))
  simpa [inverseSquare,m_first_zero ell hell] using hd.deriv

/-- The actual closed free kernel has an analytic unit with its two exact jets.
The conclusion is derived from the frozen spherical Wronskian, not assumed. -/
theorem kernel_unit_exists (ell : ℕ) (hell : 1≤ell) :
    ∃ J : ℂ→ℂ, AnalyticAt ℂ J 0 ∧
      kernel ell=ᶠ[𝓝 (0:ℂ)] (fun w => w*J w) ∧
      J 0=1/((2*ell+1:ℕ):ℂ) ∧ deriv J 0=0 := by
  obtain ⟨u,hu,hq,hu0,hu1⟩ := primitive_factor (2*ell)
    (quotient_analytic ell) (inverse_square_analytic ell)
    (quotient_zero ell) (quotient_derivative ell)
  let J : ℂ→ℂ := fun w => (m ell w)^2/C ell*u w
  have hJ : AnalyticAt ℂ J 0 :=
    (((m_analytic ell 0).pow 2).div analyticAt_const (constant_nonzero ell)).mul hu
  have hu1z : deriv u 0=0 := by rw [hu1,inverse_square_derivative_zero ell hell,zero_div]
  refine ⟨J,hJ,?_,?_,?_⟩
  · have hm := (m_analytic ell 0).continuousAt.eventually_ne (m_zero_nonzero ell)
    filter_upwards [hq,hm] with w hw hmw
    by_cases hz : w=0
    · simp [hz,kernel_zero]
    rw [kernel_off_zero ell hz,raw_kernel_mn]
    have hnum : m ell w*n ell w-(m ell w)^2=(m ell w)^2*quotient ell w := by
      dsimp [quotient]
      field_simp [hmw]
      ring
    rw [hnum,hw,pow_succ]
    dsimp [J]
    field_simp [constant_nonzero ell,pow_ne_zero (2*ell) hz]
    ring
  · dsimp [J]
    rw [hu0]
    dsimp [inverseSquare]
    have hd : 2*(ell:ℂ)+1≠0 := by exact_mod_cast (by omega : 2*ell+1≠0)
    field_simp [m_zero_nonzero ell,constant_nonzero ell,hd]
  · have hd := (((m_hasDerivAt ell 0).pow 2).div_const (C ell)).mul
      hu.differentiableAt.hasDerivAt
    simpa [J,m_first_zero ell hell,hu1z] using hd.deriv

end RWZ.SphericalVolterraPrimitive
