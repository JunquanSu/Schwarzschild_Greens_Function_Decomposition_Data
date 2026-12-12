import RWZ.NIAHighFrequencyDenominator

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- Regularized ACTUAL bank Green value. The hatted IN and the incidence
use the same plus regularizer on each bank, so its factor cancels exactly.
No periodic exterior rho or guessed opposite-bank column is introduced. -/
noncomputable def regularBankGreen (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a R σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  (PhysicalIncidenceProjector.hatState p ell hell R (min X Y) s).1*
    ContinuedUP.value p ell σ s (max X Y)/
    ((-2*s)*PhysicalIncidenceProjector.hatA p ell hell a R σ s)

theorem regular_bank_green_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) a)
    (hn : HorizonNonresonant s) (hd : 0≤(damping s σ).re)
    (hA : PhysicalIncidenceProjector.hatA p ell hell a R σ s≠0) (X Y : ℝ) :
    regularBankGreen p ell hell a R σ s X Y=ContinuedUP.green p ell hell σ s X Y := by
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  have haa := PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell ha hR hσ hs hn hd
  have hf : PhysicalIncidenceProjector.factor s≠0 := by
    intro he
    exact hA (by rw [haa,he,zero_mul])
  have hai : PhysicalIncidence.Ainc p ell hell σ s≠0 := by
    intro he
    exact hA (by rw [haa,he,mul_zero])
  have hw : ContinuedUP.fullW p ell hell σ s≠0 := by
    intro he
    exact hai ((PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ hs0).mpr he)
  have hh : (PhysicalIncidenceProjector.hatState p ell hell R (min X Y) s).1=
      PhysicalIncidenceProjector.factor s*(ContinuedUP.incoming p ell hell s).value (min X Y) := by
    rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell ha hR hs hn]
    rfl
  unfold regularBankGreen
  rw [hh,haa,ContinuedUP.green_quotient]
  unfold PhysicalIncidence.Ainc
  field_simp [hf,hs0,hw]
  ring

/-- Nonvacuous actual physical bank limit even AT a horizon lattice
point. The only denominator premise is the regularized incidence there;
the downstream actual N1 floor supplies it on the high real axis. -/
theorem regular_bank_green_lateral (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hσ : σ=1 ∨ σ= -1)
    (hA : PhysicalIncidenceProjector.hatA p ell hell a R σ (-(R:ℂ))≠0)
    (X Y : ℝ) :
    Tendsto (fun j => ContinuedUP.green p ell hell σ
      (strictApproach σ (-(R:ℂ)) j) X Y) atTop
      (𝓝 (regularBankGreen p ell hell a R σ (-(R:ℂ)) X Y)) := by
  have ht := strict_approach_tendsto σ (-(R:ℂ))
  have hs := mem_closedBall_self ha.le (x:= -(R:ℂ))
  have hsn := (PhysicalIncidenceProjector.disk_domain p ell ha hR hs).2.2.2.1
  have hd : 0≤(damping (-(R:ℂ)) σ).re := by
    simp [damping,speed,Complex.mul_re]
  have hH := ((PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR (min X Y)
    _ hs).continuousAt.tendsto).comp ht
  have hHv := (continuous_fst.tendsto _).comp hH
  have hU := (continuous_fst.tendsto _).comp
    (ContinuedUP.state_strictApproach_limit p ell hell hσ hsn hd (max X Y))
  have hAlim := ((PhysicalIncidenceProjector.hatA_analytic_disk p ell hell ha hR hσ
    _ hs).continuousAt.tendsto).comp ht
  have hl := (hHv.mul hU).div ((ht.const_mul (-2)).mul hAlim)
    (mul_ne_zero (mul_ne_zero (by norm_num) hsn) hA)
  have heA : ∀ᶠ j in atTop,
      PhysicalIncidenceProjector.hatA p ell hell a R σ (strictApproach σ (-(R:ℂ)) j)≠0 :=
    hAlim.eventually (eventually_ne_nhds hA)
  have hmem : ∀ᶠ j in atTop, strictApproach σ (-(R:ℂ)) j∈closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds (mem_ball_self ha))).mono
      (fun _ hj => ball_subset_closedBall hj)
  change Tendsto _ atTop (𝓝 (regularBankGreen p ell hell a R σ (-(R:ℂ)) X Y)) at hl
  apply hl.congr'
  filter_upwards [heA,hmem] with j hjA hj
  exact regular_bank_green_ordinary p ell hell ha hR hσ hj
    (full_kernel_bank_nonresonant (strict_approach_mem hσ hd j))
    (strict_approach_mem hσ hd j).le hjA X Y

end RWZ.NIAHighFrequency
