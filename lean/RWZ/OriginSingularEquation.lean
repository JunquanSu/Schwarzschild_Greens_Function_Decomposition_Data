import RWZ.OriginSingularReduction

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_singular_physical_radial_ode (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane →
      originRWClearedResidual L ν z (originSingularPhysical L ν z)
        (deriv (originSingularPhysical L ν) z) (deriv (deriv (originSingularPhysical L ν)) z) = 0 := by
  let F := originRegularPhysical L ν
  let S := originSingularPhysical L ν
  have hgne : ∀ᶠ z : ℂ in 𝓝 0, originRegularSum L ν z ≠ 0 :=
    (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt.tendsto.eventually_ne
      (by rw [origin_regular_sum_zero]; norm_num)
  filter_upwards [(origin_regular_physical_analytic L ν 0 (by simp)).eventually_analyticAt,
    origin_singular_physical_analytic L ν,(origin_singular_physical_wronskian L ν).eventually_nhds,
    hgne,origin_local_convergence L ν] with z hF hS hW hg hconv
  intro hs
  have h0 := Complex.slitPlane_ne_zero hs
  have hSa := hS hs
  have hA := ((hasDerivAt_id z).sub_const 1).div (hasDerivAt_id z) h0
  have hWr := ((hF.differentiableAt.hasDerivAt).mul hSa.deriv.differentiableAt.hasDerivAt).sub
    ((hSa.differentiableAt.hasDerivAt).mul hF.deriv.differentiableAt.hasDerivAt)
  have hD := hA.mul hWr
  have he : (fun w => (w-1)/w*(F w*deriv S w-S w*deriv F w)) =ᶠ[𝓝 z] (fun _ => (4:ℂ)) := by
    filter_upwards [hW,isOpen_slitPlane.eventually_mem hs] with w hw hws
    have hh := hw hws
    dsimp [wronskian,originRegularXState,originSingularXState] at hh
    dsimp [F,S]
    linear_combination hh
  have hD' := hD.congr_of_eventuallyEq he.symm
  have ht := hD'.unique (hasDerivAt_const z (4:ℂ))
  have hraw : (z-(z-1))/z^2*(F z*deriv S z-S z*deriv F z)+
      (z-1)/z*(F z*deriv (deriv S) z-S z*deriv (deriv F) z) = 0 := by
    dsimp only [id_eq] at ht
    change _ = 0 at ht
    linear_combination ht
  have halg : F z*originRWClearedResidual L ν z (S z) (deriv S z) (deriv (deriv S) z)-
      S z*originRWClearedResidual L ν z (F z) (deriv F z) (deriv (deriv F) z) =
      z^3*(z-1)*((z-(z-1))/z^2*(F z*deriv S z-S z*deriv F z)+
        (z-1)/z*(F z*deriv (deriv S) z-S z*deriv (deriv F) z)) := by
    unfold originRWClearedResidual
    field_simp [h0]
    ring
  have hFode := origin_regular_physical_radial_ode L ν z hconv h0
  change originRWClearedResidual L ν z (F z) (deriv F z) (deriv (deriv F) z)=0 at hFode
  rw [hFode,mul_zero,sub_zero,hraw,mul_zero] at halg
  have hFn : F z ≠ 0 := mul_ne_zero (pow_ne_zero 3 h0) hg
  exact (mul_eq_zero.mp halg).resolve_left hFn

theorem origin_singular_physical_x_ode (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane →
      (z-1)/z*deriv (originSingularXState L ν) z =
        (ν^2+complexRWPotential L z)*originSingularPhysical L ν z := by
  filter_upwards [origin_singular_physical_radial_ode L ν,
    origin_singular_physical_analytic L ν] with z ho hS
  intro hs
  have h0 := Complex.slitPlane_ne_zero hs
  have ha := hS hs
  have hA := ((hasDerivAt_id z).sub_const 1).div (hasDerivAt_id z) h0
  have hd := hA.mul ha.deriv.differentiableAt.hasDerivAt
  change (z-1)/z*deriv (fun w => (w-1)/w*deriv (originSingularPhysical L ν) w) z = _
  simp only [id_eq,one_mul,mul_one] at hd
  rw [hd.deriv]
  apply sub_eq_zero.mp
  calc
    _ = originRWClearedResidual L ν z (originSingularPhysical L ν z)
        (deriv (originSingularPhysical L ν) z)
        (deriv (deriv (originSingularPhysical L ν)) z)/z^4 := by
      unfold complexRWPotential originRWClearedResidual
      field_simp [h0]
      ring
    _ = 0 := by rw [ho hs,zero_div]

end RWZ
