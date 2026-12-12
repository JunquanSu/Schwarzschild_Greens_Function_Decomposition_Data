import RWZ.PhysicalHorizonDiskControls
import RWZ.ComplexHorizonReal

namespace RWZ
open Real Complex Filter MeasureTheory
open scoped Topology

private theorem h8_eventually_nonzero (c : ℕ → ℂ) (κ : ℂ)
    (hκ : ‖κ‖ = 1/(2*π))
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖c N-(-1:ℂ)^N*κ‖ ≤ K/sqrt (N:ℝ)) :
    ∀ᶠ N in atTop, c N ≠ 0 := by
  obtain ⟨K,hK,hb⟩ := hb
  obtain ⟨M,hM⟩ := exists_nat_gt ((4*π*K)^2)
  filter_upwards [eventually_ge_atTop (max 2 M)] with N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hMN : M ≤ N := (le_max_right _ _).trans hN
  have hRN : (4*π*K)^2 < (N:ℝ) := hM.trans_le (by exact_mod_cast hMN)
  have hs : 4*π*K < sqrt (N:ℝ) := by
    have hh := sqrt_lt_sqrt (sq_nonneg (4*π*K)) hRN
    simpa only [sqrt_sq_eq_abs,abs_of_nonneg (show 0 ≤ 4*π*K by positivity)] using hh
  have hsp : 0 < sqrt (N:ℝ) := by positivity
  have herr : K/sqrt (N:ℝ) < 1/(4*π) := by
    apply (div_lt_div_iff₀ hsp (by positivity : 0 < 4*π)).mpr
    nlinarith
  have hcmp : 1/(4*π) < 1/(2*π) := by
    apply (div_lt_div_iff₀ (by positivity : 0 < 4*π) (by positivity : 0 < 2*π)).mpr
    linarith [pi_pos]
  intro hc
  have hh := hb N hN2
  rw [hc,zero_sub,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hκ] at hh
  linarith

theorem physical_rw_source_residues_eventually_nonzero (L : ℝ) :
    ∀ᶠ N in atTop, physicalSourceResidue (physicalRWCoeff L) N ≠ 0 := by
  apply h8_eventually_nonzero _ (1/(2*π)) _ (physical_rw_source_h8 L)
  simp [norm_div,norm_mul,Complex.norm_real,abs_of_pos pi_pos]

theorem physical_zerilli_source_residues_eventually_nonzero {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N in atTop, physicalSourceResidue (physicalZerilliCoeff lam) N ≠ 0 := by
  apply h8_eventually_nonzero _ (-1/(2*π)) _ (physical_zerilli_source_h8 hlam)
  simp [norm_div,norm_mul,Complex.norm_real,abs_of_pos pi_pos]

theorem complex_horizon_positive_real_nonzero {V : ℝ → ℝ} (hV : Integrable V)
    (hVc : Continuous V) (hpos : ∀ X, 0 ≤ V X) (s : ℝ) (hs : 0 < s)
    (hsmall : potentialMass V < s) (X : ℝ) : complexHorizonIN V (s:ℂ) X ≠ 0 := by
  have hQ : 0 ≤ potentialMass V := integral_nonneg (fun u => abs_nonneg _)
  have h2s : potentialMass V < 2*s := by linarith
  have hF := (horizon_envelope_control (by linarith : 0 < 2*s) hV hpos h2s).2 X |>.1
  have hH : 0 < horizonIN V (2*s) X := by
    unfold horizonIN
    exact mul_pos (exp_pos _) (by linarith)
  rw [complex_horizon_real_jost hs hV hVc hpos hsmall]
  exact Complex.ofReal_ne_zero.mpr hH.ne'

private theorem nonanalytic_of_nonzero_residue {F : ℂ → ℂ} {t r : ℂ}
    (hr : Tendsto (fun s => (s-t)*F s) (𝓝[≠] t) (𝓝 r)) (hr0 : r ≠ 0) :
    ¬AnalyticAt ℂ F t := by
  intro hF
  have hp : Tendsto (fun s : ℂ => s-t) (𝓝[≠] t) (𝓝 0) := by
    have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] t) (𝓝 t) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hid.sub_const t
  have hf : Tendsto F (𝓝[≠] t) (𝓝 (F t)) :=
    hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz := hp.mul hf
  simp only [zero_mul] at hz
  exact hr0 (tendsto_nhds_unique hr hz)

/-- Actual high-lattice axial horizon poles at every X<0. These are poles
of the physical radial family, not an assertion about poles of its Green
quotient, whose possible Wronskian cancellations remain separate. -/
theorem physical_rw_horizon_eventual_poles_left (L : ℝ) (hL : 6 ≤ L) (X : ℝ) (hX : X < 0) :
    ∀ᶠ N : ℕ in atTop,
      MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalRWCoeff L) s X) (-(N:ℂ)/2) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalRWCoeff L) s X)
          (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r) ∧
        ¬AnalyticAt ℂ (fun s => physicalFrobeniusHorizon (physicalRWCoeff L) s X) (-(N:ℂ)/2) := by
  have htop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [physical_rw_source_residues_eventually_nonzero L,
    htop.eventually_gt_atTop (2*potentialMass (physicalRW L)),
    eventually_gt_atTop (0:ℕ)] with N hres hmass hN
  have hs : 0 < (N:ℝ)/2 := by positivity
  have hlarge : potentialMass (physicalRW L) < (N:ℝ)/2 := by linarith
  have hlargeC : potentialMass (physicalRW L) < ‖(N:ℂ)/2‖ := by
    simpa only [norm_div,Complex.norm_natCast,Complex.norm_ofNat] using hlarge
  have hH : complexHorizonIN (physicalRW L) ((N:ℂ)/2) X ≠ 0 := by
    have hh := complex_horizon_positive_real_nonzero (physical_rw_integrable hL)
      (physical_rw_continuous L) (fun Y => (physical_rw_positive hL Y).le) _ hs hlarge X
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hh
  have hr := physical_rw_horizon_residue_left L hL N hN hlargeC X hX
  have hn := mul_ne_zero hres hH
  refine ⟨physical_rw_horizon_meromorphic_left L N hN X hX,_,hn,hr,?_⟩
  apply nonanalytic_of_nonzero_residue (r := physicalSourceResidue (physicalRWCoeff L) N*
    complexHorizonIN (physicalRW L) ((N:ℂ)/2) X) _ hn
  simpa only [neg_div,sub_neg_eq_add] using hr

theorem physical_zerilli_horizon_eventual_poles_left {lam : ℝ} (hlam : 2 ≤ lam)
    (X : ℝ) (hX : X < 0) :
    ∀ᶠ N : ℕ in atTop,
      MeromorphicAt (fun s => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X) (-(N:ℂ)/2) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X)
          (𝓝[≠] (-(N:ℂ)/2)) (𝓝 r) ∧
        ¬AnalyticAt ℂ (fun s => physicalFrobeniusHorizon (physicalZerilliCoeff lam) s X) (-(N:ℂ)/2) := by
  have hp : 0 < lam := by linarith
  have htop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [physical_zerilli_source_residues_eventually_nonzero hp,
    htop.eventually_gt_atTop (2*potentialMass (physicalZerilli lam)),
    eventually_gt_atTop (0:ℕ)] with N hres hmass hN
  have hs : 0 < (N:ℝ)/2 := by positivity
  have hlarge : potentialMass (physicalZerilli lam) < (N:ℝ)/2 := by linarith
  have hlargeC : potentialMass (physicalZerilli lam) < ‖(N:ℂ)/2‖ := by
    simpa only [norm_div,Complex.norm_natCast,Complex.norm_ofNat] using hlarge
  have hH : complexHorizonIN (physicalZerilli lam) ((N:ℂ)/2) X ≠ 0 := by
    have hh := complex_horizon_positive_real_nonzero (physical_zerilli_integrable hlam)
      (physical_zerilli_continuous hlam)
      (fun Y => (zerilli_positive hlam (exterior_z_mem Y).1 (exterior_z_mem Y).2).le)
      _ hs hlarge X
    simpa only [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using hh
  have hr := physical_zerilli_horizon_residue_left hlam N hN hlargeC X hX
  have hn := mul_ne_zero hres hH
  refine ⟨physical_zerilli_horizon_meromorphic_left hp N hN X hX,_,hn,hr,?_⟩
  apply nonanalytic_of_nonzero_residue (r := physicalSourceResidue (physicalZerilliCoeff lam) N*
    complexHorizonIN (physicalZerilli lam) ((N:ℂ)/2) X) _ hn
  simpa only [neg_div,sub_neg_eq_add] using hr

end RWZ
