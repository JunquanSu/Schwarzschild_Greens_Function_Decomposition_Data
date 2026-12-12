import RWZ.HorizonObstructionLeaverOrdinary

namespace RWZ.HorizonObstructionLeaver
open Complex Filter
open scoped Topology

noncomputable def inverseCoordinate (v : ℂ) : ℂ := v/(1-v)
noncomputable def ungauge (N : ℕ) (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  pulledValue f (inverseCoordinate v)/gauge N (inverseCoordinate v)

theorem inverseCoordinate_zero : inverseCoordinate 0=0 := by simp [inverseCoordinate]
theorem inverseCoordinate_analytic : AnalyticAt ℂ inverseCoordinate 0 := by
  exact analyticAt_id.div (analyticAt_const.sub analyticAt_id) (by norm_num)

theorem gauge_ne_zero (N : ℕ) {u : ℂ} (hu : 1+u≠0) : gauge N u≠0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero N hu)

theorem gauge_analytic (N : ℕ) (u : ℂ) : AnalyticAt ℂ (gauge N) u := by
  exact ((analyticAt_const.mul analyticAt_id).cexp).mul ((analyticAt_const.add analyticAt_id).pow N)

theorem ungauge_analytic (N : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (ungauge N f) 0 := by
  have hq : horizonCoordinate (inverseCoordinate 0)=0 := by rw [inverseCoordinate_zero,horizonCoordinate_zero]
  have hc : AnalyticAt ℂ (fun v => horizonCoordinate (inverseCoordinate v)) 0 :=
    (horizonCoordinate_analytic _).comp inverseCoordinate_analytic
  have hg : AnalyticAt ℂ (fun v => gauge N (inverseCoordinate v)) 0 :=
    (gauge_analytic N _).comp inverseCoordinate_analytic
  have hfc : AnalyticAt ℂ f (horizonCoordinate (inverseCoordinate 0)) := by simpa only [hq] using hf
  have hcomp : AnalyticAt ℂ (fun v => f (horizonCoordinate (inverseCoordinate v))) 0 :=
    AnalyticAt.comp (f:=fun v => horizonCoordinate (inverseCoordinate v)) hfc hc
  exact hcomp.div hg (by simp [inverseCoordinate_zero,gauge])

theorem ungauge_zero (N : ℕ) (f : ℂ → ℂ) : ungauge N f 0=f 0 := by
  simp [ungauge,inverseCoordinate,pulledValue,horizonCoordinate,gauge]

theorem inverse_coordinate {u : ℂ} (hu : 1+u≠0) : inverseCoordinate (coordinate u)=u := by
  unfold inverseCoordinate coordinate
  field_simp (disch := simp [hu]) [hu]

theorem coordinate_inverse {v : ℂ} (hv : 1-v≠0) : coordinate (inverseCoordinate v)=v := by
  unfold inverseCoordinate coordinate
  field_simp (disch := simp [hv]) [hv]

theorem one_add_inverse_ne_zero {v : ℂ} (hv : 1-v≠0) : 1+inverseCoordinate v≠0 := by
  have he : 1+inverseCoordinate v=1/(1-v) := by
    unfold inverseCoordinate
    field_simp (disch := simp [hv]) [hv]
  rw [he]
  exact one_div_ne_zero hv

theorem gauge_ungauge (N : ℕ) (f : ℂ → ℂ) {u : ℂ} (hu : 1+u≠0) :
    gaugeValue N (ungauge N f) u=pulledValue f u := by
  unfold gaugeValue ungauge
  rw [inverse_coordinate hu]
  exact mul_div_cancel₀ _ (gauge_ne_zero N hu)

theorem gauge_ungauge_eventually (N : ℕ) (f : ℂ → ℂ) :
    gaugeValue N (ungauge N f) =ᶠ[𝓝 (0:ℂ)] pulledValue f := by
  filter_upwards [(isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
    (by norm_num : (1:ℂ)+0≠0)] with u hu
  exact gauge_ungauge N f hu

/-- All three actual rows of the local analytic ungauging. -/
theorem ungauge_rows (N : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ u in 𝓝 (0:ℂ),
      gaugeValue N (ungauge N f) u=pulledValue f u ∧
      gaugeFirst N (ungauge N f) (deriv (ungauge N f)) u=pulledFirst f u ∧
      gaugeSecond N (ungauge N f) (deriv (ungauge N f)) (deriv (deriv (ungauge N f))) u=pulledSecond f u := by
  have hA := ungauge_analytic N hf
  have ht : Tendsto coordinate (𝓝 (0:ℂ)) (𝓝 0) := by
    have hc : ContinuousAt coordinate 0 := (coordinate_hasDeriv (by norm_num : (1:ℂ)+0≠0)).continuousAt
    simpa [coordinate] using hc.tendsto
  have hq : Tendsto horizonCoordinate (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa using (horizonCoordinate_analytic 0).continuousAt.tendsto
  have hp : ∀ᶠ u in 𝓝 (0:ℂ),1+u≠0 :=
    (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds (by norm_num)
  have he := gauge_ungauge_eventually N f
  have he1 : gaugeFirst N (ungauge N f) (deriv (ungauge N f)) =ᶠ[𝓝 (0:ℂ)] pulledFirst f := by
    filter_upwards [he.deriv,ht.eventually hA.eventually_analyticAt,
      hq.eventually hf.eventually_analyticAt,hp] with u hu hAu hfu hpu
    rw [(gaugeValue_hasDeriv N hpu hAu.differentiableAt.hasDerivAt).deriv,
      (pulledValue_hasDeriv hfu).deriv] at hu
    exact hu
  filter_upwards [he,he1,he1.deriv,ht.eventually hA.eventually_analyticAt,
      hq.eventually hf.eventually_analyticAt,hp] with u hu hu1 hu2 hAu hfu hpu
  refine ⟨hu,hu1,?_⟩
  rw [(gaugeFirst_hasDeriv N hpu hAu.differentiableAt.hasDerivAt hAu.deriv.differentiableAt.hasDerivAt).deriv,
    (pulledFirst_hasDeriv hfu).deriv] at hu2
  exact hu2

end RWZ.HorizonObstructionLeaver
