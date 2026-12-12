import RWZ.ExteriorMatchingEndpointTransferFlow

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex
open scoped Topology

theorem transfer_state_analytic (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) (t : ℝ) :
    AnalyticOnNhd ℂ (fun s => transferState ell a R B s t) (closedBall (-(R:ℂ)) a) := by
  have hh := (ExteriorCollar.collar_tilt_control ha hR).2.2.2.1
  have hd := ExteriorCollar.descent_parameter_holomorphic .axial ell hell hh
    (ExteriorCollar.collar_disk_admissible ha hR hB.le (Or.inl rfl)) (transferTime R B t)
  have he : DifferentiableOn ℂ (fun s => Complex.exp (s*(Complex.I*(Real.pi:ℂ))))
      (ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1) := by fun_prop
  have hf : DifferentiableOn ℂ (fun s => transferState ell a R B s t)
      (ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1) := by
    exact (he.mul hd.differentiableOn.fst).prodMk (he.neg.mul hd.differentiableOn.snd)
  apply (hf.analyticOnNhd (ExteriorCollar.damping_domain_open _ _)).mono
  intro s hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hn)

/-- The actual physical bank is retained after the state/coordinate
change. This does not identify the horizon continuation beyond i*pi. -/
theorem transfer_state_physical_bank (ell : ℕ) (hell : 2 ≤ ell)
    {a R B t : ℝ} {s : ℂ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) (hs : ‖s+(R:ℂ)‖ ≤ a)
    (hd0 : 0 ≤ (ExteriorJost.damping s 1).re) (hT : 0 ≤ transferTime R B t) :
    transferState ell a R B s t =
      (Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*ExteriorJost.spatialJost .axial ell 1 s (fixedCollarPoint R t),
       Complex.exp (s*(Complex.I*(Real.pi:ℂ)))*deriv (ExteriorJost.spatialJost .axial ell 1 s) (fixedCollarPoint R t)/s) := by
  obtain ⟨hRp,_,heta,hh,hh1⟩ := ExteriorCollar.collar_tilt_control ha hR
  have hs0 := (ExteriorCollar.collar_disk_frequency_control ha hR hs).2.1
  have hsd : s ∈ ExteriorCollar.dampingDomain (ExteriorCollar.collarTilt a R) 1 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (ExteriorCollar.collar_disk_damping ha hR (Or.inl rfl) hs)
  have he := ExteriorCollar.descent_physical_closed_bank .axial ell hell hh hh1 hB heta (Or.inl rfl)
    hsd hs0 hd0 hT
  rw [ExteriorCollar.verticalState,fixed_collar_descent_point (ne_of_gt hRp)] at he
  simp only [transferState,actualState,he]
  apply Prod.ext
  · rfl
  · dsimp only
    ring

end RWZ.ExteriorMatchingEndpoint
