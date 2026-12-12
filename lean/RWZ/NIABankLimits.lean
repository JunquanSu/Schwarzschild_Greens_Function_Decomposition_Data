import RWZ.NIAHighFrequencyStrict

namespace RWZ.NIABankLimits
open Real Complex Set Filter Metric GreenKernel ExteriorJost NIAHighFrequency
open scoped Topology ComplexConjugate

/-- Full strict-bank limit, not only a preselected lateral sequence.
This generic consumer states its hatted-denominator condition explicitly;
the actual high-frequency wrapper below discharges it internally. -/
theorem regular_bank_green_within (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hσ : σ=1 ∨ σ= -1)
    (hA : PhysicalIncidenceProjector.hatA p ell hell a R σ (-(R:ℂ))≠0)
    (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (-(R:ℂ)))
      (𝓝 (regularBankGreen p ell hell a R σ (-(R:ℂ)) X Y)) := by
  have ht : Tendsto (fun s : ℂ => s) (𝓝[rayDampingDomain σ] (-(R:ℂ)))
      (𝓝 (-(R:ℂ))) := continuousWithinAt_id.tendsto
  have hs := mem_closedBall_self ha.le (x:= -(R:ℂ))
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  have hd : 0≤(damping (-(R:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hH := ((PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR
    (min X Y) _ hs).continuousAt.tendsto).comp ht
  have hHv := (continuous_fst.tendsto _).comp hH
  have hU := (continuous_fst.tendsto _).comp
    (ContinuedUP.state_strict_boundary_limit p ell hell hσ hs0 hd (max X Y))
  have hAlim := ((PhysicalIncidenceProjector.hatA_analytic_disk p ell hell ha hR hσ
    _ hs).continuousAt.tendsto).comp ht
  have hl := (hHv.mul hU).div ((ht.const_mul (-2)).mul hAlim)
    (mul_ne_zero (mul_ne_zero (by norm_num) hs0) hA)
  have heA : ∀ᶠ s in 𝓝[rayDampingDomain σ] (-(R:ℂ)),
      PhysicalIncidenceProjector.hatA p ell hell a R σ s≠0 :=
    hAlim.eventually (eventually_ne_nhds hA)
  have hmem : ∀ᶠ s in 𝓝[rayDampingDomain σ] (-(R:ℂ)),
      s∈closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds (mem_ball_self ha))).mono
      (fun _ hj => ball_subset_closedBall hj)
  change Tendsto _ _ (𝓝 (regularBankGreen p ell hell a R σ (-(R:ℂ)) X Y)) at hl
  apply hl.congr'
  filter_upwards [heA,hmem,self_mem_nhdsWithin] with s hAs hms hds
  exact regular_bank_green_ordinary p ell hell ha hR hσ hms
    (full_kernel_bank_nonresonant hds) hds.le hAs X Y

/-- Every sufficiently high real NIA frequency, INCLUDING the horizon
lattice. Actual full-bank limits and their exact physical jump; no chosen
approach, nonzero denominator or desired limit is a physical premise. -/
theorem actual_full_bank_limits (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 : ℝ,0<ν0 ∧ ∀ ν : ℝ,ν0≤ν → ∀ X Y : ℝ,
      (∀ σ : ℝ,(σ=1 ∨ σ= -1) →
        NeBot (𝓝[rayDampingDomain σ] (-(ν:ℂ))) ∧
        Tendsto (fun s => ContinuedUP.green p ell hell σ s X Y)
          (𝓝[rayDampingDomain σ] (-(ν:ℂ)))
          (𝓝 (regularBankGreen p ell hell 1 ν σ (-(ν:ℂ)) X Y))) ∧
      (regularBankGreen p ell hell 1 ν 1 (-(ν:ℂ)) X Y-
        regularBankGreen p ell hell 1 ν (-1) (-(ν:ℂ)) X Y)/(2*(Real.pi:ℂ)*Complex.I)=
          regularDensity p ell hell 1 ν ν X Y := by
  obtain ⟨νa,C,hνa,_hC,hb⟩ := actual_denominator p ell hell
  let ν0 := max νa (PhysicalIncidenceProjector.threshold p ell 1)
  refine ⟨ν0,hνa.trans_le (le_max_left _ _),?_⟩
  intro ν hν X Y
  have hνa' : νa≤ν := (le_max_left _ _).trans hν
  have hνj : PhysicalIncidenceProjector.threshold p ell 1≤ν := (le_max_right _ _).trans hν
  have hνp : 0<ν := hνa.trans_le hνa'
  have hs := mem_closedBall_self (by norm_num : (0:ℝ)≤1) (x:= -(ν:ℂ))
  have hp := (hb ν hνa').2.2
  have hm := other_hatted_bank_nonzero p ell hell (by norm_num) hνj hνp hs hp
  refine ⟨?_,regular_density_germ_jump p ell hell (by norm_num) hνj hνp hs hp hm X Y |>.symm⟩
  intro σ hσ
  have hd : 0≤(damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  refine ⟨ContinuedUP.boundary_filter_nontrivial hσ hd,?_⟩
  apply regular_bank_green_within p ell hell (by norm_num) hνj hσ _ X Y
  rcases hσ with rfl|rfl
  · exact hp
  · exact hm

/-- The two frequencies may approach independently from their respective
banks. A product filter retains both nonvacuous approach domains. -/
theorem actual_independent_jump (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 : ℝ,0<ν0 ∧ ∀ ν : ℝ,ν0≤ν → ∀ X Y : ℝ,
      NeBot ((𝓝[rayDampingDomain 1] (-(ν:ℂ))) ×ˢ
        (𝓝[rayDampingDomain (-1)] (-(ν:ℂ)))) ∧
      Tendsto (fun z : (ℂ × ℂ) =>
        (ContinuedUP.green p ell hell 1 z.1 X Y-
          ContinuedUP.green p ell hell (-1) z.2 X Y)/(2*(Real.pi:ℂ)*Complex.I))
        ((𝓝[rayDampingDomain 1] (-(ν:ℂ))) ×ˢ
          (𝓝[rayDampingDomain (-1)] (-(ν:ℂ))))
        (𝓝 (regularDensity p ell hell 1 ν ν X Y)) := by
  obtain ⟨ν0,hν0,hb⟩ := actual_full_bank_limits p ell hell
  refine ⟨ν0,hν0,?_⟩
  intro ν hν X Y
  obtain ⟨hl,hj⟩ := hb ν hν X Y
  have hp := hl 1 (Or.inl rfl)
  have hm := hl (-1) (Or.inr rfl)
  refine ⟨hp.1.prod hm.1,?_⟩
  rw [←hj]
  exact ((hp.2.comp tendsto_fst).sub (hm.2.comp tendsto_snd)).div_const _

end RWZ.NIABankLimits
