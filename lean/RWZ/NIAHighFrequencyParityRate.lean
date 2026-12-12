import RWZ.NIAHighFrequencyParityBound

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

/-- Actual Zerilli value rate at EVERY high real frequency, lattice
included. The positive-X sign reversal uses the actual RW derivative row;
the lower AS denominator is cleared by an explicit automatic2gamma cutoff. -/
theorem actual_polar_weighted_horizon (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖(spatialWeight ν X:ℂ)*normalizedH .polar ell hell ν X (-(ν:ℂ))-
        (dominantWave .polar X (2*Real.pi*ν):ℂ)‖≤C/Real.sqrt ν := by
  obtain ⟨νh,Ch,hνh,hCh,hh⟩ := actual_rw_weighted_horizon ell hell hX
  obtain ⟨νp,Cp,hνp,hCp,hp⟩ := actual_rw_weighted_first ell hell hX
  let γ := darbouxGamma (multipoleL ell)
  let U := physicalDarbouxU (multipoleL ell) X
  have hγ : 0<γ := exterior_parity_gamma_positive ell hell
  let ν0 := max νh (max νp (max (PhysicalIncidenceProjector.threshold .axial ell 1)
    (max (PhysicalIncidenceProjector.threshold .polar ell 1) (max 1 (2*γ)))))
  let C := 2*Cp+2*‖U‖*Ch+2*(‖U‖+γ)
  refine ⟨ν0,C,hνh.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro ν hν
  have hνh' : νh≤ν := (le_max_left _ _).trans hν
  have hνp' : νp≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hr : PhysicalIncidenceProjector.threshold .axial ell 1≤ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))
  have hz : PhysicalIncidenceProjector.threshold .polar ell 1≤ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν)))
  have hn1 : 1≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))))
  have hnγ : 2*γ≤ν := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))))
  have hs0 : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hn1).ne')
  have hd := normalized_h_darboux_disk ell hell (by norm_num) hr hz X
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  have hD : ((γ:ℂ)-(ν:ℂ))*normalizedH .polar ell hell ν X (-(ν:ℂ))=
      normalizedHX .axial ell hell ν X (-(ν:ℂ))+U*normalizedH .axial ell hell ν X (-(ν:ℂ)) := by
    simpa only [γ,U,sub_eq_add_neg] using hd
  have he : ((γ:ℂ)-(ν:ℂ))*((spatialWeight ν X:ℂ)*normalizedH .polar ell hell ν X (-(ν:ℂ)))=
      (-(ν:ℂ))*((spatialWeight ν X:ℂ)*(normalizedHX .axial ell hell ν X (-(ν:ℂ))/(-(ν:ℂ))))+
        U*((spatialWeight ν X:ℂ)*normalizedH .axial ell hell ν X (-(ν:ℂ))) := by
    rw [show (-(ν:ℂ))*((spatialWeight ν X:ℂ)*(normalizedHX .axial ell hell ν X (-(ν:ℂ))/(-(ν:ℂ))))=
      (spatialWeight ν X:ℂ)*normalizedHX .axial ell hell ν X (-(ν:ℂ)) by
        field_simp [hs0,Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hn1).ne']]
    linear_combination (spatialWeight ν X:ℂ)*hD
  exact darboux_value_error hn1 hγ.le hnγ hCh.le hCp.le he (hh ν hνh') (hp ν hνp')
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using dominant_wave_bound .axial X (2*Real.pi*ν))
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using dominant_wave_bound .polar X (2*Real.pi*ν))

theorem actual_weighted_horizon (p : Parity) (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖(spatialWeight ν X:ℂ)*normalizedH p ell hell ν X (-(ν:ℂ))-
        (dominantWave p X (2*Real.pi*ν):ℂ)‖≤C/Real.sqrt ν := by
  cases p
  · exact actual_rw_weighted_horizon ell hell hX
  · exact actual_polar_weighted_horizon ell hell hX

theorem actual_denominator (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖normalizedA p ell hell 1 ν (-(ν:ℂ))-modelWaveDenominator (2*Real.pi*ν)‖≤C/Real.sqrt ν ∧
      1/2≤‖normalizedA p ell hell 1 ν (-(ν:ℂ))‖ ∧
      PhysicalIncidenceProjector.hatA p ell hell 1 ν 1 (-(ν:ℂ))≠0 := by
  cases p
  · exact actual_rw_denominator ell hell
  · exact actual_polar_denominator ell hell

end RWZ.NIAHighFrequency
