import RWZ.LowFrequencyAmplitudeImaginary

namespace RWZ.SphericalVolterraPrimitive
open Polynomial Complex Set Filter
open scoped Topology

noncomputable def P (ell : ℕ) : ℂ[X] := lowFrequencyAmplitudeComplexPolynomial ell
noncomputable def m (ell : ℕ) (w : ℂ) : ℂ := Complex.exp (-w)*(P ell).eval w
noncomputable def n (ell : ℕ) (w : ℂ) : ℂ := Complex.exp w*(P ell).eval (-w)
noncomputable def mFirst (ell : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-w)*((P ell).derivative.eval w-(P ell).eval w)
noncomputable def nFirst (ell : ℕ) (w : ℂ) : ℂ :=
  Complex.exp w*((P ell).eval (-w)-(P ell).derivative.eval (-w))
noncomputable def C (ell : ℕ) : ℂ := 2*(-1:ℂ)^ell

noncomputable def rawKernel (ell : ℕ) (w : ℂ) : ℂ :=
  ((P ell).eval w*(P ell).eval (-w)-Complex.exp (-2*w)*((P ell).eval w)^2)/
    (C ell*w^(2*ell))
noncomputable def kernel (ell : ℕ) (w : ℂ) : ℂ := if w=0 then 0 else rawKernel ell w

theorem constant_nonzero (ell : ℕ) : C ell≠0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

theorem polynomial_zero_nonzero (ell : ℕ) : (P ell).eval 0≠0 := by
  simpa only [P,Complex.ofReal_zero,zero_mul] using low_frequency_amplitude_imaginary_ne_zero ell 0

theorem m_zero_nonzero (ell : ℕ) : m ell 0≠0 := by
  simpa [m] using polynomial_zero_nonzero ell

theorem m_analytic (ell : ℕ) (w : ℂ) : AnalyticAt ℂ (m ell) w := by
  exact ((Complex.differentiable_exp.comp differentiable_neg).mul
    (P ell).differentiable).analyticAt w

theorem n_analytic (ell : ℕ) (w : ℂ) : AnalyticAt ℂ (n ell) w := by
  exact (Complex.differentiable_exp.mul
    ((P ell).differentiable.comp differentiable_neg)).analyticAt w

theorem m_hasDerivAt (ell : ℕ) (w : ℂ) : HasDerivAt (m ell) (mFirst ell w) w := by
  convert (((hasDerivAt_id w).neg).cexp).mul ((P ell).hasDerivAt w) using 1
  · dsimp [mFirst]
    ring

theorem n_hasDerivAt (ell : ℕ) (w : ℂ) : HasDerivAt (n ell) (nFirst ell w) w := by
  have hp := ((P ell).hasDerivAt (-w)).comp w (hasDerivAt_id w).neg
  convert (hasDerivAt_id w).cexp.mul hp using 1
  · dsimp [nFirst]
    ring

theorem m_first_zero (ell : ℕ) (hell : 1≤ell) : mFirst ell 0=0 := by
  simp only [mFirst,neg_zero,Complex.exp_zero,one_mul,P,
    low_frequency_amplitude_complex_first_zero ell hell,low_frequency_amplitude_complex_zero,sub_self]

theorem n_zero_eq_m (ell : ℕ) : n ell 0=m ell 0 := by simp [n,m]

/-- Exact FREE reference Wronskian. No Schwarz second solution is used. -/
theorem normalized_wronskian (ell : ℕ) (w : ℂ) :
    m ell w*nFirst ell w-n ell w*mFirst ell w=C ell*w^(2*ell) := by
  calc
    _ = (Complex.exp (-w)*Complex.exp w)*
      (2*(P ell).eval w*(P ell).eval (-w)-
        (P ell).eval w*(P ell).derivative.eval (-w)-
        (P ell).eval (-w)*(P ell).derivative.eval w) := by
      dsimp [m,n,mFirst,nFirst]
      ring
    _ = _ := by
      rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
      exact low_frequency_amplitude_spherical_wronskian ell w

theorem m_mul_n (ell : ℕ) (w : ℂ) :
    m ell w*n ell w=(P ell).eval w*(P ell).eval (-w) := by
  calc
    _ = (Complex.exp (-w)*Complex.exp w)*((P ell).eval w*(P ell).eval (-w)) := by
      dsimp [m,n]
      ring
    _ = _ := by rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem m_square (ell : ℕ) (w : ℂ) :
    (m ell w)^2=Complex.exp (-2*w)*((P ell).eval w)^2 := by
  have he : Complex.exp (-2*w)=Complex.exp (-w)*Complex.exp (-w) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  rw [he]
  dsimp [m]
  ring

theorem raw_kernel_mn (ell : ℕ) (w : ℂ) :
    rawKernel ell w=(m ell w*n ell w-(m ell w)^2)/(C ell*w^(2*ell)) := by
  rw [m_mul_n,m_square]
  rfl

theorem kernel_zero (ell : ℕ) : kernel ell 0=0 := by simp [kernel]
theorem kernel_off_zero (ell : ℕ) {w : ℂ} (hw : w≠0) : kernel ell w=rawKernel ell w := by
  simp only [kernel,if_neg hw]

end RWZ.SphericalVolterraPrimitive
