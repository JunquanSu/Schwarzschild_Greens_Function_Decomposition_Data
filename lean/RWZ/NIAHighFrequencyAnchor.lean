import RWZ.NIAHighFrequencyActualRate

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- Independence of the actual gap-free horizon from its auxiliary real
anchor, AT lattice points as well. A common genuine bank sequence lies in
both fixed disks eventually, and uniqueness of its limits proves equality. -/
theorem hat_state_anchor_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a b R S ν : ℝ} (ha : 0<a) (hb : 0<b)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hS : PhysicalIncidenceProjector.threshold p ell b≤S)
    (hr : -(ν:ℂ)∈ball (-(R:ℂ)) a) (hs : -(ν:ℂ)∈ball (-(S:ℂ)) b) (X : ℝ) :
    PhysicalIncidenceProjector.hatState p ell hell R X (-(ν:ℂ))=
      PhysicalIncidenceProjector.hatState p ell hell S X (-(ν:ℂ)) := by
  have ht := strict_approach_tendsto 1 (-(ν:ℂ))
  have hmemR : ∀ᶠ j in atTop, strictApproach 1 (-(ν:ℂ)) j∈closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds hr)).mono (fun _ hj => ball_subset_closedBall hj)
  have hmemS : ∀ᶠ j in atTop, strictApproach 1 (-(ν:ℂ)) j∈closedBall (-(S:ℂ)) b :=
    (ht.eventually (isOpen_ball.mem_nhds hs)).mono (fun _ hj => ball_subset_closedBall hj)
  have hlimR := ((PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR X _
    (ball_subset_closedBall hr)).continuousAt.tendsto).comp ht
  have hlimS := ((PhysicalIncidenceProjector.hatState_analytic_disk p ell hell hb hS X _
    (ball_subset_closedBall hs)).continuousAt.tendsto).comp ht
  apply tendsto_nhds_unique hlimR
  apply hlimS.congr'
  filter_upwards [hmemR,hmemS] with j hjR hjS
  have hd := strict_approach_mem (Or.inl rfl) (s:= -(ν:ℂ))
    (by simp [damping,speed,Complex.mul_re]) j
  simp only [Function.comp_def]
  rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell hb hS hjS (full_kernel_bank_nonresonant hd) X,
    PhysicalIncidenceProjector.hatState_ordinary p ell hell ha hR hjR (full_kernel_bank_nonresonant hd) X]

theorem hat_a_anchor_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a b R S ν σ : ℝ} (ha : 0<a) (hb : 0<b)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    (hS : PhysicalIncidenceProjector.threshold p ell b≤S) (hσ : σ=1 ∨ σ= -1)
    (hr : -(ν:ℂ)∈ball (-(R:ℂ)) a) (hs : -(ν:ℂ)∈ball (-(S:ℂ)) b) :
    PhysicalIncidenceProjector.hatA p ell hell a R σ (-(ν:ℂ))=
      PhysicalIncidenceProjector.hatA p ell hell b S σ (-(ν:ℂ)) := by
  have ht := strict_approach_tendsto σ (-(ν:ℂ))
  have hmemR : ∀ᶠ j in atTop, strictApproach σ (-(ν:ℂ)) j∈closedBall (-(R:ℂ)) a :=
    (ht.eventually (isOpen_ball.mem_nhds hr)).mono (fun _ hj => ball_subset_closedBall hj)
  have hmemS : ∀ᶠ j in atTop, strictApproach σ (-(ν:ℂ)) j∈closedBall (-(S:ℂ)) b :=
    (ht.eventually (isOpen_ball.mem_nhds hs)).mono (fun _ hj => ball_subset_closedBall hj)
  have hlimR := ((PhysicalIncidenceProjector.hatA_analytic_disk p ell hell ha hR hσ _
    (ball_subset_closedBall hr)).continuousAt.tendsto).comp ht
  have hlimS := ((PhysicalIncidenceProjector.hatA_analytic_disk p ell hell hb hS hσ _
    (ball_subset_closedBall hs)).continuousAt.tendsto).comp ht
  apply tendsto_nhds_unique hlimR
  apply hlimS.congr'
  filter_upwards [hmemR,hmemS] with j hjR hjS
  have hd := strict_approach_mem hσ (s:= -(ν:ℂ))
    (by simp [damping,speed,Complex.mul_re]) j
  simp only [Function.comp_def]
  rw [PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell hb hS hσ hjS
      (full_kernel_bank_nonresonant hd) hd.le,
    PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell ha hR hσ hjR
      (full_kernel_bank_nonresonant hd) hd.le]

theorem moving_normalized_h_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : PhysicalIncidenceProjector.threshold p ell 1<ν) (X : ℝ) :
    ContinuousAt (fun u : ℝ => normalizedH p ell hell u X (-(u:ℂ))) ν := by
  have hR := hν.le
  have hp : Continuous (fun u : ℝ => -(u:ℂ)) := by fun_prop
  have hc := (normalized_h_analytic_disk p ell hell (a:=1) (by norm_num) hR X _
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))).continuousAt.comp (f:=fun u : ℝ => -(u:ℂ))
      (hp.continuousAt : ContinuousAt (fun u : ℝ => -(u:ℂ)) ν)
  apply hc.congr
  have hm : ∀ᶠ u : ℝ in 𝓝 ν, -(u:ℂ)∈ball (-(ν:ℂ)) 1 :=
    (hp.continuousAt.tendsto).eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1)))
  have hcut : ∀ᶠ u : ℝ in 𝓝 ν, PhysicalIncidenceProjector.threshold p ell 1<u :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hν
  filter_upwards [hm,hcut] with u hu huc
  simp only [Function.comp_def]
  unfold normalizedH
  rw [hat_state_anchor_real p ell hell (a:=1) (b:=1) (by norm_num) (by norm_num)
    hR huc.le hu (mem_ball_self (by norm_num : (0:ℝ)<1)) X]

theorem moving_normalized_a_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : PhysicalIncidenceProjector.threshold p ell 1<ν) :
    ContinuousAt (fun u : ℝ => normalizedA p ell hell 1 u (-(u:ℂ))) ν := by
  have hR := hν.le
  have hp : Continuous (fun u : ℝ => -(u:ℂ)) := by fun_prop
  have hm : AnalyticAt ℂ (fun s => normalizedA p ell hell 1 ν s) (-(ν:ℂ)) := by
    have hphi : AnalyticAt ℂ normalizingPhase (-(ν:ℂ)) := by
      have he : AnalyticAt ℂ horizonFloquetMultiplier (-(ν:ℂ)) := by unfold horizonFloquetMultiplier;fun_prop
      exact he.div analyticAt_const (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact hphi.mul (PhysicalIncidenceProjector.hatA_analytic_disk p ell hell (a:=1)
      (by norm_num) hR (Or.inl rfl) _ (mem_closedBall_self (by norm_num : (0:ℝ)≤1)))
  have hc := hm.continuousAt.comp (f:=fun u : ℝ => -(u:ℂ))
    (hp.continuousAt : ContinuousAt (fun u : ℝ => -(u:ℂ)) ν)
  apply hc.congr
  have hmem : ∀ᶠ u : ℝ in 𝓝 ν, -(u:ℂ)∈ball (-(ν:ℂ)) 1 :=
    (hp.continuousAt.tendsto).eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1)))
  have hcut : ∀ᶠ u : ℝ in 𝓝 ν, PhysicalIncidenceProjector.threshold p ell 1<u :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hν
  filter_upwards [hmem,hcut] with u hu huc
  simp only [Function.comp_def]
  unfold normalizedA
  rw [hat_a_anchor_real p ell hell (a:=1) (b:=1) (by norm_num) (by norm_num)
    hR huc.le (Or.inl rfl) hu (mem_ball_self (by norm_num : (0:ℝ)<1))]

end RWZ.NIAHighFrequency
