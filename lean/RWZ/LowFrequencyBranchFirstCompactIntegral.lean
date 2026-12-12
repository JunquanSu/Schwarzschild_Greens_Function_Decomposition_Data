import RWZ.LowFrequencyBranchFirstFrequency

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Compact-parameter integral instrument, consumed immediately by the
actual true finite-kernel theorem. Keeping its function argument abstract
avoids elaborating the exterior inverse formula inside every DCT step. -/
theorem compact_integral_first (F : ℂ → ℝ → ℂ) (D : ℂ × ℝ → ℂ)
    {δ t u : ℝ} (hδ : 0 < δ) (htu : t ≤ u)
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (Metric.closedBall (0:ℂ) δ ×ˢ Icc t u))
    (hD : ContinuousOn D (Metric.closedBall (0:ℂ) δ ×ˢ Icc t u))
    (hd : ∀ s ∈ Metric.closedBall (0:ℂ) δ, ∀ a ∈ Icc t u,
      HasDerivAt (fun w => F w a) (D (s,a)) s) :
    HasDerivAt (fun s : ℂ => ∫ a in t..u,F s a) (∫ a in t..u,D (0,a)) 0 := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) δ).prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hFi (s : ℂ) (hs : s ∈ Metric.closedBall (0:ℂ) δ) : IntegrableOn (F s) (Ioc t u) := by
    have hh : ContinuousOn (F s) (Icc t u) :=
      hF.comp (f:=fun a : ℝ => (s,a)) (continuous_const.prodMk continuous_id).continuousOn
        (fun a ha => ⟨hs,ha⟩)
    exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h0 : (0:ℂ) ∈ Metric.closedBall (0:ℂ) δ := Metric.mem_closedBall_self hδ.le
  have hdi : IntegrableOn (fun a : ℝ => D (0,a)) (Ioc t u) := by
    have hh : ContinuousOn (fun a : ℝ => D (0,a)) (Icc t u) :=
      hD.comp (f:=fun a : ℝ => ((0:ℂ),a))
        (continuous_const.prodMk continuous_id).continuousOn (fun a ha => ⟨h0,ha⟩)
    exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : ∀ᶠ s : ℂ in 𝓝 0, AEStronglyMeasurable (F s) (volume.restrict (Ioc t u)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with s hs
    exact (hFi s (Metric.ball_subset_closedBall hs)).aestronglyMeasurable
  have hb : ∀ᵐ a : ℝ ∂volume.restrict (Ioc t u),
      ∀ s ∈ Metric.ball (0:ℂ) δ, ‖D (s,a)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha s hs
    exact hC (s,a) ⟨Metric.ball_subset_closedBall hs,⟨ha.1.le,ha.2⟩⟩
  have hdiff : ∀ᵐ a : ℝ ∂volume.restrict (Ioc t u), ∀ s ∈ Metric.ball (0:ℂ) δ,
      HasDerivAt (fun w => F w a) (D (s,a)) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha s hs
    exact hd s (Metric.ball_subset_closedBall hs) a ⟨ha.1.le,ha.2⟩
  have hw : IntegrableOn (fun _a : ℝ => C) (Ioc t u) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=fun s a => D (s,a)) (μ:=volume.restrict (Ioc t u)) (x₀:=(0:ℂ)) (bound:=fun _ => C)
    hδ hm (hFi 0 h0)
    hdi.aestronglyMeasurable hb hw hdiff).2
  simpa only [intervalIntegral.integral_of_le htu] using hh

end RWZ.LowFrequencyBranchFirst.Frequency
