import RWZ.NonASStripIncidenceBoundaryGeometry

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog
open scoped Topology

/-- Only an intermediate tested-Delta statement. All local-coordinate data
here are supplied by actual_origin_two_chart_coordinates in the final
consumer. BOTH rows pass to the actual left-disk boundary; no assigned
cut-center value or desired global matching is assumed. -/
theorem actual_model_boundary_rows (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) (hD : HorizonCutCancellation.reducedW .axial ell hell (NegativeRadialCharts.sign upper) N=0)
    {δ r : ℝ} (hr : 0<r) (h1 : r<1) (hrδ : r<δ) (a b : ℂ)
    (hv : AnalyticOnNhd ℂ (modelValue (multipoleL ell) N upper a b) (slitDomain δ))
    (hf : AnalyticOnNhd ℂ (modelFirst (multipoleL ell) N upper a b) (slitDomain δ))
    (hmv : EqOn (NegativeRadialCharts.value (multipoleL ell) N upper)
      (modelValue (multipoleL ell) N upper a b) (halfDisk δ upper))
    (hmf : EqOn (NegativeRadialCharts.first (multipoleL ell) N upper)
      (modelFirst (multipoleL ell) N upper a b) (halfDisk δ upper)) :
    coefficient ell hell N upper*modelValue (multipoleL ell) N upper a b (r:ℂ)=
      physicalFrobeniusHorizon (physicalRWCoeff (multipoleL ell)) (nu N) (boundaryPoint r upper 0) ∧
    coefficient ell hell N upper*modelFirst (multipoleL ell) N upper a b (r:ℂ)=
      physicalFrobeniusHorizonState (physicalRWCoeff (multipoleL ell)) (nu N) (boundaryPoint r upper 0) := by
  have hrs : (r:ℂ)∈slitDomain δ := ⟨mem_ball_zero_iff.mpr (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrδ),
    Complex.mem_slitPlane_iff.mpr (Or.inl hr)⟩
  have hρ := actual_boundary_rho_tendsto hr h1 upper
  have hX : Tendsto (boundaryPoint r upper) (𝓝[>] (0:ℝ)) (𝓝 (boundaryPoint r upper 0)) :=
    (boundary_point_continuous r upper).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsrc := horizon_floquet_physical_system .axial ell hell (nu N) (boundaryPoint r upper 0)
    (HorizonRadialCompanion.positive_lattice_nonresonant hN)
    (by rw [boundary_point_re];exact real_phi_negative hr h1)
  have hev : ∀ᶠt : ℝ in 𝓝[>] (0:ℝ),
      coefficient ell hell N upper*modelValue (multipoleL ell) N upper a b (boundaryRho r upper t)=
        physicalFrobeniusHorizon (physicalRWCoeff (multipoleL ell)) (nu N) (boundaryPoint r upper t) := by
    have hn : ∀ᶠt : ℝ in 𝓝[>] (0:ℝ),‖boundaryRho r upper t‖<δ :=
      hρ.norm.eventually (gt_mem_nhds (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrδ))
    filter_upwards [hn,self_mem_nhdsWithin,(show ∀ᶠt : ℝ in 𝓝 (0:ℝ),t<Real.pi from Iio_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with t hn ht htpi
    have hh := actual_left_rows_of_Delta_zero ell hell hN upper hD
      (boundary_point_half_strip (r:=r) upper ht htpi) (by rw [boundary_point_re];exact real_phi_negative hr h1)
    have hm : boundaryRho r upper t∈halfDisk δ upper :=
      ⟨mem_ball_zero_iff.mpr hn,actual_boundary_rho_domain hr h1 upper ht htpi⟩
    exact (congrArg (fun z=>coefficient ell hell N upper*z) (hmv hm)).symm.trans hh.1
  have hef : ∀ᶠt : ℝ in 𝓝[>] (0:ℝ),
      coefficient ell hell N upper*modelFirst (multipoleL ell) N upper a b (boundaryRho r upper t)=
        physicalFrobeniusHorizonState (physicalRWCoeff (multipoleL ell)) (nu N) (boundaryPoint r upper t) := by
    have hn : ∀ᶠt : ℝ in 𝓝[>] (0:ℝ),‖boundaryRho r upper t‖<δ :=
      hρ.norm.eventually (gt_mem_nhds (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hrδ))
    filter_upwards [hn,self_mem_nhdsWithin,(show ∀ᶠt : ℝ in 𝓝 (0:ℝ),t<Real.pi from Iio_mem_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds] with t hn ht htpi
    have hh := actual_left_rows_of_Delta_zero ell hell hN upper hD
      (boundary_point_half_strip (r:=r) upper ht htpi) (by rw [boundary_point_re];exact real_phi_negative hr h1)
    have hm : boundaryRho r upper t∈halfDisk δ upper :=
      ⟨mem_ball_zero_iff.mpr hn,actual_boundary_rho_domain hr h1 upper ht htpi⟩
    exact (congrArg (fun z=>coefficient ell hell N upper*z) (hmf hm)).symm.trans hh.2
  exact ⟨tendsto_nhds_unique ((hv _ hrs).continuousAt.tendsto.comp hρ |>.const_mul _)
      ((hsrc.1.continuousAt.tendsto.comp hX).congr' (hev.mono (fun _ h=>h.symm))),
    tendsto_nhds_unique ((hf _ hrs).continuousAt.tendsto.comp hρ |>.const_mul _)
      ((hsrc.2.continuousAt.tendsto.comp hX).congr' (hef.mono (fun _ h=>h.symm)))⟩

end RWZ.NonASStripIncidence
