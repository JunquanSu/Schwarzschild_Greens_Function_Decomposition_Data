import RWZ.CriticalExteriorDomainHeight

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The relative approach filter is nontrivial; this affine path witnesses
that fact, without supplying any radial-limit premise. -/
theorem critical_exterior_domain_axis_tendsto :
    Tendsto (fun h : ℝ => (h:ℂ)+criticalExteriorDomainPoint) (𝓝[>] (0:ℝ))
      criticalExteriorDomainApproach := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun h : ℝ => (h:ℂ)+criticalExteriorDomainPoint) (𝓝 (0:ℝ))
        (𝓝 criticalExteriorDomainPoint) := by
      simpa only [Complex.ofReal_zero,zero_add] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).add (tendsto_const_nhds (x := criticalExteriorDomainPoint))
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa [exteriorRightHalfPlane,criticalExteriorDomainPoint] using hh

theorem critical_exterior_domain_nonbot : NeBot criticalExteriorDomainApproach :=
  critical_exterior_domain_axis_tendsto.neBot

/-- A continuous observable of an actual radial cluster agrees with its
already proved scalar limit. This is a filter lemma, not a radial-limit input. -/
theorem critical_exterior_domain_cluster_transfer {E : Type*} [TopologicalSpace E] [T2Space E]
    (ρ : ℂ) (hρ : MapClusterPt ρ criticalExteriorDomainApproach exteriorComplexRho)
    (g : ℂ → E) (hg : ContinuousAt g ρ) (a : E)
    (ht : Tendsto (fun X : ℂ => g (exteriorComplexRho X)) criticalExteriorDomainApproach (𝓝 a)) :
    g ρ = a := by
  letI : NeBot (𝓝 ρ ⊓ Filter.map exteriorComplexRho criticalExteriorDomainApproach) := hρ
  have hm : Tendsto g (Filter.map exteriorComplexRho criticalExteriorDomainApproach) (𝓝 a) :=
    tendsto_map'_iff.mpr ht
  exact tendsto_nhds_unique (hg.tendsto.mono_left inf_le_left) (hm.mono_left inf_le_right)

theorem critical_exterior_domain_exp_limit :
    Tendsto (fun X : ℂ => (exteriorComplexRho X-1)*Complex.exp (exteriorComplexRho X))
      criticalExteriorDomainApproach (𝓝 (-1:ℂ)) := by
  have ht : Tendsto Complex.exp criticalExteriorDomainApproach (𝓝 (-1:ℂ)) := by
    simpa only [criticalExteriorDomainPoint,Complex.exp_pi_mul_I] using
      (Complex.continuous_exp.tendsto criticalExteriorDomainPoint).mono_left
        (show criticalExteriorDomainApproach ≤ 𝓝 criticalExteriorDomainPoint from nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [critical_exterior_domain_positive] with X hX
  exact (exterior_complex_exp_inverse X hX).symm

/-- Strict convexity of exp has only one real tangency solution.
This avoids any assumed positivity or convergence of a polar scale. -/
theorem critical_exterior_domain_real_exp_unique (r : ℝ) (he : (r-1)*Real.exp r = -1) : r = 0 := by
  by_contra hn
  have hs := Real.add_one_lt_exp (neg_ne_zero.mpr hn)
  have heq : 1-r = 1/Real.exp r := (eq_div_iff (Real.exp_ne_zero r)).mpr (by linarith)
  rw [Real.exp_neg] at hs
  rw [one_div] at heq
  linarith

/-- ACTUAL whole-right-halfplane critical inverse limit. Compactness is
applied only after the physical inverse and its sheet have been constructed.
No rho-limit, WKB estimate, or frequency-matching premise is used. -/
theorem critical_exterior_domain_rho_zero :
    Tendsto exteriorComplexRho criticalExteriorDomainApproach (𝓝 (0:ℂ)) := by
  obtain ⟨M,hM,hbound⟩ := exterior_inverse_compact_image (π+1) (by positivity)
  have hmem : ∀ᶠ X : ℂ in criticalExteriorDomainApproach,
      exteriorComplexRho X ∈ closedBall (0:ℂ) M := by
    filter_upwards [critical_exterior_domain_positive,
      critical_exterior_domain_re.eventually_lt_const (by norm_num : (0:ℝ) < 1),
      critical_exterior_domain_im.eventually (lt_mem_nhds pi_pos),
      critical_exterior_domain_im.eventually_lt_const (show π < π+1 by linarith)]
      with X hX hre hy0 hy1
    have hb := hbound X hX hre.le (by rw [abs_of_pos hy0]; exact hy1.le)
    simpa only [mem_closedBall,dist_zero_right] using hb
  apply (isCompact_closedBall (0:ℂ) M).tendsto_nhds_of_unique_mapClusterPt hmem
  intro ρ hρM hρ
  have him : ρ.im = 0 := critical_exterior_domain_cluster_transfer ρ hρ Complex.im
    Complex.continuous_im.continuousAt 0 critical_exterior_domain_rho_im_zero
  have hex : (ρ-1)*Complex.exp ρ = -1 := critical_exterior_domain_cluster_transfer ρ hρ
    (fun z : ℂ => (z-1)*Complex.exp z) (by fun_prop) (-1) critical_exterior_domain_exp_limit
  have hr : ρ = (ρ.re:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him
  rw [hr,← Complex.ofReal_exp] at hex
  have hreal : (ρ.re-1)*Real.exp ρ.re = -1 := by exact_mod_cast hex
  have hz := critical_exterior_domain_real_exp_unique ρ.re hreal
  apply Complex.ext
  · simpa only [Complex.zero_re] using hz
  · simpa only [Complex.zero_im] using him

end RWZ
