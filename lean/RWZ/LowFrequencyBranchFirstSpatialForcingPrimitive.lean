import RWZ.LowFrequencyBranchFirstSpatialFar
import RWZ.LowFrequencyBranchFirstClosedActualFar
import Mathlib.Data.Nat.Choose.Sum

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

/-- Explicit finite primitive of (r-1)^k Log(r-1). Every coefficient
and index is printed; no asymptotic integration is used. -/
noncomputable def powerLogPrimitive (k : ℕ) (r : ℂ) : ℂ :=
  (r-1)^(k+1)*(Complex.log (r-1)/((k+1:ℕ):ℂ)-1/((k+1:ℕ):ℂ)^2)

theorem power_log_primitive_derivative (k : ℕ) {r : ℂ}
    (hr : r-1∈Complex.slitPlane) :
    HasDerivAt (powerLogPrimitive k) ((r-1)^k*Complex.log (r-1)) r := by
  have hn := Complex.slitPlane_ne_zero hr
  have hk : ((k+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero k
  have hx := (hasDerivAt_id r).sub_const 1
  have hl := (Complex.hasDerivAt_log hr).comp r hx
  have hd := (hx.pow (k+1)).mul ((hl.div_const ((k+1:ℕ):ℂ)).sub_const (1/((k+1:ℕ):ℂ)^2))
  apply hd.congr_deriv
  simp only [Nat.add_sub_cancel,mul_one,id_eq,Function.comp_apply]
  rw [pow_succ]
  generalize hq : r-1=q
  generalize hc : ((k+1:ℕ):ℂ)=c
  have hqn : q≠0 := by rw [←hq];exact hn
  have hcn : c≠0 := by rw [←hc];exact hk
  field_simp [hqn,hcn]
  ring

/-- Actual finite C_n satisfying C_n'=B_n' Log(r-1). This is used
to express the same zero-kernel frequency jet on the spatial sheet. -/
noncomputable def radialLogPrimitive (n : ℕ) (r : ℂ) : ℂ :=
  (Complex.log (r-1))^2/2+
    ∑ j ∈ Finset.range (n+1),∑ k ∈ Finset.range (j+1),
      (j.choose k:ℂ)*powerLogPrimitive k r

theorem actual_binomial_shift (j : ℕ) (r : ℂ) :
    (∑ k ∈ Finset.range (j+1),(j.choose k:ℂ)*(r-1)^k)=r^j := by
  have he := add_pow (r-1) (1:ℂ) j
  simpa only [sub_add_cancel,one_pow,mul_one,one_mul,mul_comm] using he.symm

theorem radial_log_primitive_derivative (n : ℕ) {r : ℂ}
    (hr : r-1∈Complex.slitPlane) :
    HasDerivAt (radialLogPrimitive n)
      (r^(n+1)/(r-1)*Complex.log (r-1)) r := by
  have hn := Complex.slitPlane_ne_zero hr
  have hl := (Complex.hasDerivAt_log hr).comp r ((hasDerivAt_id r).sub_const 1)
  have hp := HasDerivAt.sum (u:=Finset.range (n+1)) (fun j _ =>
    HasDerivAt.sum (u:=Finset.range (j+1)) (fun k _ =>
      (power_log_primitive_derivative k hr).const_mul (j.choose k:ℂ)))
  have hd := ((hl.pow 2).div_const 2).add hp
  apply hd.congr_deriv
  have hsum (j : ℕ) : (∑ k ∈ Finset.range (j+1),(j.choose k:ℂ)*
      ((r-1)^k*Complex.log (r-1)))=r^j*Complex.log (r-1) := by
    rw [←actual_binomial_shift j r,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hsum]
  have hg := geom_sum_mul r (n+1)
  simp only [mul_one,Function.comp_apply,id_eq,pow_one,Nat.cast_ofNat]
  rw [←Finset.sum_mul]
  have hG : (∑ i ∈ Finset.range (n+1),r^i)+1/(r-1)=r^(n+1)/(r-1) := by
    field_simp [hn]
    linear_combination hg
  rw [←hG]
  ring

/-- The exact log-cancelled expression whose spatial derivative is
(B_n(r)-B_n(a))/r after composition with the actual rho inverse. -/
noncomputable def kernelPrimitive (n : ℕ) (a r : ℂ) : ℂ :=
  (radialPrimitive n r-radialPrimitive n a)*Complex.log (r-1)-
    (radialLogPrimitive n r-radialLogPrimitive n a)

theorem actual_kernel_primitive_zero (n : ℕ) (a : ℂ) : kernelPrimitive n a a=0 := by
  simp only [kernelPrimitive,sub_self,zero_mul,sub_zero]

theorem actual_kernel_primitive_radial_derivative (n : ℕ) (a : ℂ) {r : ℂ}
    (hr : r-1∈Complex.slitPlane) :
    HasDerivAt (kernelPrimitive n a) ((radialPrimitive n r-radialPrimitive n a)/(r-1)) r := by
  have hB := (radial_primitive_derivative n hr).sub_const (radialPrimitive n a)
  have hL := (Complex.hasDerivAt_log hr).comp r ((hasDerivAt_id r).sub_const 1)
  have hC := (radial_log_primitive_derivative n hr).sub_const (radialLogPrimitive n a)
  apply ((hB.mul hL).sub hC).congr_deriv
  simp only [mul_one,Function.comp_apply,id_eq]
  ring

theorem actual_kernel_primitive_spatial_derivative (ell : ℕ) (a : ℂ) {Z : ℂ}
    (hZ : Z∈exteriorAnalyticDomain) :
    HasDerivAt (fun W => kernelPrimitive (2*ell) a (exteriorAnalyticRho W))
      ((radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) a)/
        exteriorAnalyticRho Z) Z := by
  have hi := exterior_analytic_inverse Z hZ
  have hr := exterior_slit_rho_ne_zero hi.1
  have h1 := Complex.slitPlane_ne_zero hi.1
  apply ((actual_kernel_primitive_radial_derivative (2*ell) a hi.1).comp Z
    (low_frequency_amplitude_sheet_rho_derivative Z hZ)).congr_deriv
  dsimp [lowFrequencyAmplitudeF]
  field_simp [hr,h1]

end RWZ.LowFrequencyBranchFirst.SpatialForcing
