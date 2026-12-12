import RWZ.ExteriorJostClosedState

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def strictApproach (σ : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  s-speed σ*((((n:ℝ)+1)⁻¹:ℝ):ℂ)

theorem strict_approach_tendsto (σ : ℝ) (s : ℂ) :
    Tendsto (strictApproach σ s) atTop (𝓝 s) := by
  have ht : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => s) atTop (𝓝 s)).sub
    (ht.ofReal.const_mul (speed σ))
  simpa only [Complex.ofReal_zero,mul_zero,sub_zero] using hh

theorem strict_approach_damping {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s : ℂ) (n : ℕ) :
    damping (strictApproach σ s n) σ = damping s σ+((((n:ℝ)+1)⁻¹:ℝ):ℂ) := by
  unfold strictApproach damping
  ring_nf
  simp only [speed_sq hσ] <;> ring

theorem strict_approach_mem {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 ≤ (damping s σ).re) (n : ℕ) : strictApproach σ s n ∈ rayDampingDomain σ := by
  change 0 < (damping (strictApproach σ s n) σ).re
  rw [strict_approach_damping hσ,Complex.add_re,Complex.ofReal_re]
  have hp : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  linarith

/-- The boundary filter in the continuity theorem is nontrivial: an
explicit sequence of strict damping parameters approaches every closed
damping point. This prevents a vacuous boundary-limit interpretation. -/
theorem strict_boundary_filter_neBot {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hd : 0 ≤ (damping s σ).re) : NeBot (𝓝[rayDampingDomain σ] s) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  exact mem_closure_of_tendsto (strict_approach_tendsto σ s)
    (Eventually.of_forall (strict_approach_mem hσ hd))

/-- For k=i*s, sigma=+1 approaches the right frequency side and
sigma=-1 the left. This exact coordinate relation labels the paths;
analytic UP identification comes from the separate overlap theorem. -/
theorem frequency_approach_real (σ : ℝ) (s : ℂ) (n : ℕ) :
    (Complex.I*strictApproach σ s n).re = (Complex.I*s).re+σ*((n:ℝ)+1)⁻¹ := by
  simp only [strictApproach,speed,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem actual_state_approach_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    Tendsto (fun n => (outgoingJost p ell h σ (strictApproach σ s n) t,
        outgoingPrime p ell h σ (strictApproach σ s n) t)) atTop
      (𝓝 (outgoingJost p ell h σ s t,outgoingPrime p ell h σ s t)) := by
  have ht : Tendsto (strictApproach σ s) atTop (𝓝[rayDampingDomain σ] s) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨strict_approach_tendsto σ s,Eventually.of_forall (strict_approach_mem hσ hd)⟩
  exact (outgoing_strict_boundary_limit p ell hell hh hσ hs hd t).comp ht

end RWZ.ExteriorJost
