import RWZ.ExteriorJostRay

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem wave_prime_derivative {z : ℂ} {W : ℝ → ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    HasDerivAt (wavePrime W z) ((z^2+W x)*wave W z x) x := by
  have he : deriv (wave W z) = wavePrime W z := funext (fun y => (in_derivative hz hz0 hi hc y).deriv)
  simpa only [he] using in_second_derivative hz hz0 hi hc x

theorem outgoing_prime_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    HasDerivAt (outgoingPrime p ell h σ s)
      (speed σ*(s^2+exteriorPotential p ell (exteriorRayPoint h 0 σ t))*outgoingJost p ell h σ s t) t := by
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have he := ((wave_prime_derivative hd hz hi hc (-t)).scomp t (hasDerivAt_id t).neg).const_mul
    (-Complex.exp (-s*(h:ℂ))/speed σ)
  convert he using 1
  simp only [outgoingJost,rayPotential,neg_neg,neg_smul,one_smul]
  field_simp [speed_ne_zero hσ]
  simp only [damping,mul_pow,neg_mul]
  ring_nf
  simp only [speed_sq hσ] <;> ring

/-- The actual outgoing normalized Volterra equation, with the spatial
Jacobian v=i*sigma and the physical glued Q printed explicitly. -/
theorem outgoing_volterra (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    rayEnvelope p ell h σ s t = 1+(speed σ/(2*s))*∫ u in Ioi t,
      (1-Complex.exp (-2*damping s σ*(u-t:ℝ)))*
        exteriorPotential p ell (exteriorRayPoint h 0 σ u)*rayEnvelope p ell h σ s u := by
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  let F : ℝ → ℂ := fun u => (1-Complex.exp (-2*damping s σ*(u-t:ℝ)))*
    exteriorPotential p ell (exteriorRayPoint h 0 σ u)*rayEnvelope p ell h σ s u
  have he : (∫ u in Iic (-t), (1-Complex.exp (-2*damping s σ*(-t-u:ℝ)))*
      rayPotential p ell h σ u*envelope (rayPotential p ell h σ) (damping s σ) u) =
      -(∫ u in Ioi t, F u) := by
    calc
      _ = ∫ u in Iic (-t), -F (-u) := by
        apply integral_congr_ae
        filter_upwards [] with u
        dsimp [F,rayPotential,rayEnvelope]
        rw [neg_neg,show -t-u = -u-t by ring]
        ring
      _ = -(∫ u in Iic (-t), F (-u)) := integral_neg _
      _ = _ := by rw [integral_comp_neg_Iic,neg_neg]
  change envelope (rayPotential p ell h σ) (damping s σ) (-t) = _
  rw [envelope_equation_Iic hd hz hi hc (-t),he]
  change 1+_*(-(∫ u in Ioi t, F u)) = 1+_*(∫ u in Ioi t, F u)
  congr 1
  field_simp [damping,hs,speed_ne_zero hσ]
  ring_nf
  simp only [speed_sq hσ] <;> ring

end RWZ.ExteriorJost
