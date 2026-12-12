import RWZ.QNMFirstCorrectionRootTaylor

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- R is fixed. The first model has ONE exponential frequency factor;
its derivative at a zero therefore has no half-order correction. -/
theorem first_model_hasDerivAt (ell : ℕ) (R : ℝ) (s : ℂ) :
    HasDerivAt (firstIncidenceModel ell R)
      ((4*(π:ℂ)*I)*(1-firstIncidenceModel ell R s)) s := by
  let c := rootProfileCoefficient ell/(sqrt R:ℂ)
  let z := -4*(π:ℂ)*I*(s-center 0)
  have he := (Complex.hasDerivAt_exp z).comp s
    (((hasDerivAt_id s).sub_const (center 0)).const_mul (-4*(π:ℂ)*I))
  have hh := ((hasDerivAt_const s (1:ℂ)).sub he).add (he.const_mul c)
  convert hh using 1
  · funext t
    exact first_incidence_translate ell 0 R t
  · rw [first_incidence_translate ell 0 R s]
    dsimp [c,z]
    ring

theorem model_derivative_residual_bound (ell : ℕ) {R C : ℝ} {s : ℂ} (hR : 0<R)
    (hf : ‖firstIncidenceModel ell R s‖≤C/R) :
    ‖deriv (firstIncidenceModel ell R) s-4*(π:ℂ)*I‖≤(4*π*C)/R := by
  rw [(first_model_hasDerivAt ell R s).deriv]
  have he : (4*(π:ℂ)*I)*(1-firstIncidenceModel ell R s)-4*(π:ℂ)*I=
      -(4*(π:ℂ)*I)*firstIncidenceModel ell R s := by ring
  rw [he,norm_mul,norm_neg,model_derivative_norm]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)

end RWZ.QNMFirstCorrection
