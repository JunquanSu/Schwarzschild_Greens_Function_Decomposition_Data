import RWZ.ExteriorJostClosed

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem envelope_point_closed_continuous {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ContinuousOn (fun z => envelope W z x) closedDamping := by
  intro z hz
  exact continuousWithinAt_pi.mp (envelope_closed_continuous hi hc z hz) x

theorem flux_closed_continuous {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ContinuousOn (fun z => flux W z x) closedDamping := by
  intro z hz
  let d := ‖z‖/2
  have hd : 0 < d := by dsimp [d]; exact half_pos (norm_pos_iff.mpr hz.2)
  have hdz : d < ‖z‖ := by dsimp [d]; linarith [norm_pos_iff.mpr hz.2]
  have hn : ∀ᶠ v in 𝓝[closedDamping] z, d ≤ ‖v‖ :=
    (((continuous_norm.tendsto z).eventually (eventually_gt_nhds hdz)).mono (fun _ h => h.le)).filter_mono
      nhdsWithin_le_nhds
  let F : ℂ → ℝ → ℂ := fun v => (Iic x).indicator
    (fun u => Complex.exp (-2*v*(x-u:ℝ))*density W v u)
  let A := Real.exp (mass W/d)
  have hm : ∀ᶠ v in 𝓝[closedDamping] z, AEStronglyMeasurable (F v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (((show Continuous (fun u : ℝ => Complex.exp (-2*v*(x-u:ℝ))) by fun_prop).aestronglyMeasurable).mul
      (density_integrable hv.1 hv.2 hi hc).aestronglyMeasurable).indicator measurableSet_Iic
  have hb : ∀ᶠ v in 𝓝[closedDamping] z, ∀ᵐ u, ‖F v u‖ ≤ A*‖W u‖ := by
    filter_upwards [hn,self_mem_nhdsWithin] with v hvn hv
    apply Eventually.of_forall
    intro u
    have he : ‖envelope W v u‖ ≤ A :=
      (envelope_uniform_bound hv.1 hv.2 hi hc u).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (mass_nonneg W) hd hvn))
    by_cases hu : u ∈ Iic x
    · simp only [F,indicator_of_mem hu,density,norm_mul]
      calc
        _ ≤ 1*(‖W u‖*A) := mul_le_mul
          (complex_horizon_damping_bound hv.1 (sub_nonneg.mpr hu))
          (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity) (by norm_num)
        _ = _ := by ring
    · simp only [F,indicator_of_not_mem hu,norm_zero]
      positivity
  have hp : ∀ᵐ u, ContinuousWithinAt (fun v => F v u) closedDamping z := by
    apply Eventually.of_forall
    intro u
    by_cases hu : u ∈ Iic x
    · simp only [F,indicator_of_mem hu,density]
      exact (show Continuous (fun v : ℂ => Complex.exp (-2*v*(x-u:ℝ))) by fun_prop).continuousWithinAt.mul
        (continuousWithinAt_const.mul (envelope_point_closed_continuous hi hc u z hz))
    · simp only [F,indicator_of_not_mem hu]
      exact continuousWithinAt_const
  have hh := continuousWithinAt_of_dominated hm hb (hi.norm.const_mul A) hp
  have he : (fun v => ∫ u, F v u) = (fun v => flux W v x) := by
    funext v
    dsimp [F]
    rw [integral_indicator measurableSet_Iic,flux_integral]
  rwa [he] at hh

theorem wave_closed_continuous {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ContinuousOn (fun z => wave W z x) closedDamping :=
  (by fun_prop : Continuous (fun z : ℂ => Complex.exp (z*(x:ℂ)))).continuousOn.mul
    (envelope_point_closed_continuous hi hc x)

theorem wave_prime_closed_continuous {W : ℝ → ℂ} (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ContinuousOn (fun z => wavePrime W z x) closedDamping := by
  unfold wavePrime
  exact (by fun_prop : Continuous (fun z : ℂ => Complex.exp (z*(x:ℂ)))).continuousOn.mul
    ((continuousOn_id.mul (envelope_point_closed_continuous hi hc x)).add (flux_closed_continuous hi hc x))

def closedRayDamping (σ : ℝ) : Set ℂ := {s | 0 ≤ (damping s σ).re ∧ s ≠ 0}

theorem outgoing_closed_parameter_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ContinuousOn (fun s => outgoingJost p ell h σ s t) (closedRayDamping σ) ∧
    ContinuousOn (fun s => outgoingPrime p ell h σ s t) (closedRayDamping σ) := by
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hz : ContinuousOn (fun s => damping s σ) (closedRayDamping σ) := by unfold damping; fun_prop
  have hm : MapsTo (fun s => damping s σ) (closedRayDamping σ) closedDamping :=
    fun _ hs => ⟨hs.1,damping_ne_zero hs.2 hσ⟩
  constructor
  · exact (by fun_prop : Continuous (fun s : ℂ => Complex.exp (-s*(h:ℂ)))).continuousOn.mul
      ((wave_closed_continuous hi hc (-t)).comp hz hm)
  · exact (by fun_prop : Continuous (fun s : ℂ => -Complex.exp (-s*(h:ℂ))/speed σ)).continuousOn.mul
      ((wave_prime_closed_continuous hi hc (-t)).comp hz hm)

/-- The constructed boundary state is the actual limit from the strict
damping domain, including nonzero zero-damping parameters. -/
theorem outgoing_strict_boundary_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h σ : ℝ} {s : ℂ} (hh : 0 < h) (hσ : σ = 1 ∨ σ = -1)
    (hs : s ≠ 0) (hd : 0 ≤ (damping s σ).re) (t : ℝ) :
    Tendsto (fun v => (outgoingJost p ell h σ v t,outgoingPrime p ell h σ v t))
      (𝓝[rayDampingDomain σ] s)
      (𝓝 (outgoingJost p ell h σ s t,outgoingPrime p ell h σ s t)) := by
  have hb := outgoing_closed_parameter_continuous p ell hell hh hσ t
  have hsub : rayDampingDomain σ ⊆ closedRayDamping σ := by
    intro v hv
    refine ⟨hv.le,?_⟩
    intro he
    have hh : 0 < (damping (0:ℂ) σ).re := by simpa only [he] using hv
    norm_num [damping] at hh
  exact ((hb.1 s ⟨hd,hs⟩).mono hsub).prodMk ((hb.2 s ⟨hd,hs⟩).mono hsub)

end RWZ.ExteriorJost
