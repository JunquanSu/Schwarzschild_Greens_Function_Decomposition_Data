import RWZ.HorizonObstructionLeaverUngauge

namespace RWZ.HorizonObstructionLeaver
open Complex Filter PowerSeries
open scoped Topology

private theorem zero_eventually_of_punctured {f : ℂ → ℂ} (hc : ContinuousAt f 0)
    (h : ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → f z=0) : ∀ᶠ z in 𝓝 (0:ℂ),f z=0 := by
  have hp : f =ᶠ[𝓝[≠] (0:ℂ)] 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hne
    exact hz hne
  have hz : f 0=0 := tendsto_nhds_unique
    (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hp.symm)
  filter_upwards [h] with z h
  by_cases he : z=0
  · simpa only [he] using hz
  · exact h he

noncomputable def actualLeaver (L : ℝ) (N : ℕ) : ℂ → ℂ := ungauge N (actualEnvelope L N)

@[simp] theorem actualLeaver_zero (L : ℝ) (N : ℕ) : actualLeaver L N 0=1 := by
  rw [actualLeaver,ungauge_zero,actualEnvelope_zero]

theorem actualLeaver_analytic (L : ℝ) (N : ℕ) : AnalyticAt ℂ (actualLeaver L N) 0 :=
  ungauge_analytic N (actualEnvelope_analytic L N)

/-- The actual Lambert--Frobenius resonant unit solution is transformed,
with both genuine derivative rows, to the exact Leaver equation. -/
theorem actual_zero_residue_Leaver_ode (L : ℝ) (N : ℕ) (hN : 0<N)
    (hz : physicalFrobeniusResidue (physicalRWCoeff L) N=0) :
    ∀ᶠ v in 𝓝 (0:ℂ),leaverOperator L N v (actualLeaver L N v)
      (deriv (actualLeaver L N) v) (deriv (deriv (actualLeaver L N)) v)=0 := by
  let A := actualLeaver L N
  have hA : AnalyticAt ℂ A 0 := actualLeaver_analytic L N
  have hp : ∀ᶠ u in 𝓝 (0:ℂ),1+u≠0 :=
    (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds (by norm_num)
  have hu : ∀ᶠ u in 𝓝 (0:ℂ),u≠0 →
      leaverOperator L N (coordinate u) (A (coordinate u))
        (deriv A (coordinate u)) (deriv (deriv A) (coordinate u))=0 := by
    filter_upwards [actual_pulled_ode L N hN hz,ungauge_rows N (actualEnvelope_analytic L N),hp]
      with u hODE hrows hpu hune
    have hcleared : clearedEnvelope L N u (gaugeValue N A u)
        (gaugeFirst N A (deriv A) u) (gaugeSecond N A (deriv A) (deriv (deriv A)) u)=0 := by
      dsimp only [A,actualLeaver]
      rw [hrows.1,hrows.2.1,hrows.2.2,actual_RW_potential_clearing L N u _ _ _ hune hpu,hODE,mul_zero]
    rw [actual_gauge_operator L N A (deriv A) (deriv (deriv A)) u hpu] at hcleared
    exact (mul_eq_zero.mp hcleared).resolve_left (mul_ne_zero (gauge_ne_zero N hpu) hpu)
  have ht : Tendsto inverseCoordinate (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa only [inverseCoordinate_zero] using inverseCoordinate_analytic.continuousAt.tendsto
  have hm : ∀ᶠ v in 𝓝 (0:ℂ),1-v≠0 :=
    (isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const).mem_nhds (by norm_num)
  have hnear : ∀ᶠ v in 𝓝 (0:ℂ),v≠0 →
      leaverOperator L N v (A v) (deriv A v) (deriv (deriv A) v)=0 := by
    filter_upwards [ht.eventually hu,hm] with v hv hmv hvne
    have hi : inverseCoordinate v≠0 := by
      simpa only [inverseCoordinate,ne_eq,div_eq_zero_iff,not_or] using And.intro hvne hmv
    simpa only [coordinate_inverse hmv] using hv hi
  apply zero_eventually_of_punctured (h:=hnear)
  have hf := hA.continuousAt
  have hd := hA.deriv.continuousAt
  have hdd := hA.deriv.deriv.continuousAt
  unfold leaverOperator
  fun_prop

/-- Existence of the actual unit Taylor series with the exact formal
Leaver operator zero. No coefficient recurrence is a caller premise. -/
theorem actual_zero_residue_formal (L : ℝ) (N : ℕ) (hN : 0<N)
    (hz : physicalFrobeniusResidue (physicalRWCoeff L) N=0) :
    ∃ A : PowerSeries ℂ,coeff ℂ 0 A=1 ∧ seriesOperator L N A=0 := by
  obtain ⟨A,hA⟩ := exists_scalar_expansion (actualLeaver_analytic L N)
  refine ⟨A,?_,formal_operator_of_analytic_ode L N hA (actual_zero_residue_Leaver_ode L N hN hz)⟩
  have h := hA.coeff_zero 1
  change (scalarExpansion A).coeff 0=actualLeaver L N 0 at h
  simpa only [scalarExpansion_coeff,actualLeaver_zero] using h

end RWZ.HorizonObstructionLeaver
