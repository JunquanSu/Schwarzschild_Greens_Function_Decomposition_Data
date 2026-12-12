import RWZ.GeneralASStokesContourRaySelection

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1800000

/-- Raw actual unit-UP squared measure, before Pauli's finite Laurent
algebra. This has the agreed gsrDensity interface. -/
noncomputable def gascDensity (ell:ℕ) (r:ℂ) : ℂ :=
  Complex.exp ((removableASIndex ell:ℂ)*r)*r*(r-1)^(removableASIndex ell-1)*
    (asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹)^2

theorem gasc_density_analytic (ell:ℕ) {r:ℂ} (h0:r≠0) (h1:r-1≠0) :
    AnalyticAt ℂ (gascDensity ell) r := by
  have hu : AnalyticAt ℂ (fun z:ℂ => z⁻¹) r := analyticAt_id.inv h0
  have hv : AnalyticAt ℂ (fun z:ℂ => (z-1)⁻¹) r := (analyticAt_id.sub analyticAt_const).inv h1
  have hp := ((asOutgoingB (multipoleL ell-2) (removableASIndex ell)).differentiable.analyticAt ((r-1)⁻¹)).comp
    (f:=fun z:ℂ => (z-1)⁻¹) hv
  have hR : AnalyticAt ℂ (fun z => asOutgoingR (multipoleL ell-2) (removableASIndex ell) z⁻¹ (z-1)⁻¹) r :=
    by
      unfold asOutgoingR
      exact (analyticAt_const.mul (analyticAt_const.sub hu)).mul hp
  exact (((analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_id).mul
    ((analyticAt_id.sub analyticAt_const).pow _)).mul (hR.pow 2)

/-- Actual physical squared-UP pullback on its specified Log sheet.
Integrality enters as exp(N Log(r-1))=(r-1)^N; no canceled horizon factor. -/
theorem gasc_density_pullback (ell:ℕ) (hell:2≤ell) {X:ℂ} (hX:X∈exteriorAnalyticDomain) :
    gascDensity ell (exteriorAnalyticRho X)*
      ((exteriorAnalyticRho X-1)/exteriorAnalyticRho X)=(gascAS ell X)^2 := by
  let r := exteriorAnalyticRho X
  have hi := exterior_analytic_inverse X hX
  have h0 : r≠0 := exterior_slit_rho_ne_zero hi.1
  have h1 : r-1≠0 := Complex.slitPlane_ne_zero hi.1
  have he : Complex.exp ((gascGamma ell:ℂ)*X)^2=
      Complex.exp ((removableASIndex ell:ℂ)*r)*(r-1)^removableASIndex ell := by
    rw [←Complex.exp_nat_mul]
    have hfreq := gasc_frequency ell
    have harg : (2:ℂ)*((gascGamma ell:ℂ)*X)=(removableASIndex ell:ℂ)*X := by rw [hfreq]; ring
    norm_num only [Nat.cast_ofNat]
    rw [harg,←hi.2]
    change Complex.exp ((removableASIndex ell:ℂ)*(r+Complex.log (r-1)))= _
    rw [mul_add,Complex.exp_add]
    congr 1
    rw [Complex.exp_nat_mul,Complex.exp_log h1]
  have hp : (r-1)^(removableASIndex ell-1)*(r-1)=(r-1)^removableASIndex ell := by
    rw [←pow_succ]
    congr 1
    have hn := removable_as_index_positive ell hell
    omega
  change Complex.exp ((removableASIndex ell:ℂ)*r)*r*(r-1)^(removableASIndex ell-1)*
      (asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹)^2*((r-1)/r)=
        (Complex.exp ((gascGamma ell:ℂ)*X)*
          asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹)^2
  rw [mul_pow,he]
  field_simp [h0]
  simp only [one_div]
  linear_combination Complex.exp ((removableASIndex ell:ℂ)*r)*r*
    (asOutgoingR (multipoleL ell-2) (removableASIndex ell) r⁻¹ (r-1)⁻¹)^2*hp

end RWZ
