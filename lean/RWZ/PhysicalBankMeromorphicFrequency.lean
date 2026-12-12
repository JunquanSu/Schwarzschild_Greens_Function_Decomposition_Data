import RWZ.PhysicalBankMeromorphicKernel
import RWZ.HorizonSplitResidueParameter

namespace RWZ.PhysicalBankMeromorphic
open Set Complex ExteriorJost

/-- The actual s bank becomes the right/left k halfplane, respectively.
Both the frequency and the bank label are retained. -/
theorem physical_k_bank_dictionary (σ : ℝ) (k : ℂ) :
    -Complex.I*k ∈ rayDampingDomain σ ↔ 0<σ*k.re := by
  have he : damping (-Complex.I*k) σ=(σ:ℂ)*k := by
    dsimp [damping,speed]
    ring_nf
    simp
  change 0 < (damping (-Complex.I*k) σ).re ↔ _
  rw [he]
  simp [Complex.mul_re]

/-- Literal physical inverse-frequency integrand in the k halfplane.
This is meromorphy, not a global Cauchy or infinite-contour identity. -/
theorem actual_k_integrand_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    MeromorphicOn (fun k : ℂ => Complex.exp (-Complex.I*k*(T:ℂ))*
      ContinuedUP.green p ell hell σ (-Complex.I*k) X Y) {k : ℂ | 0<σ*k.re} := by
  intro k hk
  exact horizon_meromorphic_linear_comp (-Complex.I) k (by simp)
    (actual_weighted_green_meromorphic p ell hell hσ T X Y _
      ((physical_k_bank_dictionary σ k).mpr hk))

end RWZ.PhysicalBankMeromorphic
