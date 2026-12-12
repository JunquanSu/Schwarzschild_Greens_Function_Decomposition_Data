import RWZ.HorizonSplitASConsumerBasic
import RWZ.NIABankLimits

namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost NIAHighFrequency
open scoped Topology

/-- The actual regularized full-W denominator. Its physical overlap is
proved below; it is not a prescribed model denominator. -/
noncomputable def regularizedW (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (R σ : ℝ) (s : ℂ) : ℂ :=
  (-2*s)*PhysicalIncidenceProjector.hatA p ell hell 1 R σ s

theorem regularizedW_ordinary_overlap (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R σ : ℝ} {s : ℂ}
    (hR : PhysicalIncidenceProjector.threshold p ell 1≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) 1)
    (hn : HorizonNonresonant s) (hd : 0≤(damping s σ).re) :
    regularizedW p ell hell R σ s=
      PhysicalIncidenceProjector.factor s*ContinuedUP.fullW p ell hell σ s := by
  have hs0 := (PhysicalIncidenceProjector.disk_domain p ell (by norm_num : (0:ℝ)<1) hR hs).2.2.2.1
  rw [regularizedW,PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell
    (by norm_num : (0:ℝ)<1) hR hσ hs hn hd]
  unfold PhysicalIncidence.Ainc
  field_simp [hs0]

theorem regularizedW_center_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R σ : ℝ} (hR : PhysicalIncidenceProjector.threshold p ell 1≤R)
    (hσ : σ=1 ∨ σ= -1) :
    AnalyticAt ℂ (regularizedW p ell hell R σ) (-(R:ℂ)) := by
  have hA := PhysicalIncidenceProjector.hatA_analytic_disk p ell hell
    (by norm_num : (0:ℝ)<1) hR hσ _ (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  have hc : AnalyticAt ℂ (fun s : ℂ => -2*s) (-(R:ℂ)) := by fun_prop
  exact hc.mul hA

theorem eventually_fullW_nonzero_of_hatA (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R σ : ℝ} (hR : PhysicalIncidenceProjector.threshold p ell 1≤R)
    (hσ : σ=1 ∨ σ= -1)
    (hA : PhysicalIncidenceProjector.hatA p ell hell 1 R σ (-(R:ℂ))≠0) :
    ∀ᶠ s in 𝓝[rayDampingDomain σ] (-(R:ℂ)), ContinuedUP.fullW p ell hell σ s≠0 := by
  have ha := PhysicalIncidenceProjector.hatA_analytic_disk p ell hell
    (by norm_num : (0:ℝ)<1) hR hσ _ (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  have hl : Tendsto (PhysicalIncidenceProjector.hatA p ell hell 1 R σ)
      (𝓝[rayDampingDomain σ] (-(R:ℂ)))
      (𝓝 (PhysicalIncidenceProjector.hatA p ell hell 1 R σ (-(R:ℂ)))) :=
    ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := hl.eventually (eventually_ne_nhds hA)
  have hball : ∀ᶠ s in 𝓝[rayDampingDomain σ] (-(R:ℂ)), s∈ball (-(R:ℂ)) 1 :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1)))
  have hb := hball.mono (fun _ hs => ball_subset_closedBall hs)
  filter_upwards [he,hb,self_mem_nhdsWithin] with s hAs hms hds
  have hh := PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell
    (by norm_num : (0:ℝ)<1) hR hσ hms (full_kernel_bank_nonresonant hds) hds.le
  intro hW
  apply hAs
  rw [hh,PhysicalIncidence.Ainc,hW,zero_div,mul_zero]

/-- Actual all-high real-axis bank guards, both parities and both banks.
The hatted germ is analytic/nonzero and the ordinary fullW is nonzero on
a genuine eventual strict-bank neighborhood. No caller nonzero premise. -/
theorem actual_high_bank_guards (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ,0<R0 ∧ ∀ R : ℝ,R0≤R → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      NeBot (𝓝[rayDampingDomain σ] (-(R:ℂ))) ∧
      AnalyticAt ℂ (regularizedW p ell hell R σ) (-(R:ℂ)) ∧
      regularizedW p ell hell R σ (-(R:ℂ))≠0 ∧
      (∀ᶠ s in 𝓝[rayDampingDomain σ] (-(R:ℂ)), ContinuedUP.fullW p ell hell σ s≠0) := by
  obtain ⟨Ra,C,hRa,_hC,hb⟩ := actual_denominator p ell hell
  refine ⟨max Ra (PhysicalIncidenceProjector.threshold p ell 1),
    hRa.trans_le (le_max_left _ _),?_⟩
  intro R hR σ hσ
  have hr := (le_max_left _ _).trans hR
  have hj := (le_max_right _ _).trans hR
  have hRp : 0<R := hRa.trans_le hr
  have hp := (hb R hr).2.2
  have hA : PhysicalIncidenceProjector.hatA p ell hell 1 R σ (-(R:ℂ))≠0 := by
    rcases hσ with rfl|rfl
    · exact hp
    · exact other_hatted_bank_nonzero p ell hell (by norm_num) hj hRp
        (mem_closedBall_self (by norm_num)) hp
  refine ⟨?_,regularizedW_center_analytic p ell hell hj hσ,?_,
    eventually_fullW_nonzero_of_hatA p ell hell hj hσ hA⟩
  · simpa only [Complex.ofReal_neg] using real_bank_nontrivial σ (-R) hσ
  · exact mul_ne_zero (mul_ne_zero (by norm_num)
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRp.ne'))) hA

end RWZ.HorizonSplitASConsumer
