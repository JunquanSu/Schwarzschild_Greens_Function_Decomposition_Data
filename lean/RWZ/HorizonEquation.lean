import RWZ.HorizonEnvelope

namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology

/-- The ACTUAL horizon sum solves its integral equation; exchange of infinite
sum and integral is justified by a summable integral-norm bound. -/
theorem horizon_envelope_equation {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (X : ℝ) :
    horizonEnvelope V ν X = 1+∫ u, horizonKernel ν X u*V u*horizonEnvelope V ν u := by
  let r := potentialMass V/ν
  let F : ℕ → ℝ → ℝ := fun n u => horizonKernel ν X u*V u*horizonTerm V ν n u
  have hr0 : 0 ≤ r := div_nonneg (integral_nonneg (fun u => abs_nonneg _)) hν.le
  have hr1 : r < 1 := (div_lt_one hν).mpr hsmall
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).summable
  have hp (n : ℕ) (u : ℝ) : 0 ≤ F n u :=
    mul_nonneg (mul_nonneg (horizon_kernel_bounds hν X u).1 (hpos u))
      ((horizon_term_control hν hV hpos n).2 u).1
  have hi (n : ℕ) : Integrable (F n) := by
    have hc := horizon_term_control hν hV hpos n
    have hb (u : ℝ) : |horizonTerm V ν n u| ≤ r^n := by
      rw [abs_of_nonneg (hc.2 u).1]
      exact (hc.2 u).2
    exact ((horizon_operator_control hν (by positivity : 0 ≤ r^n) hV hc.1 hb).1 X).1
  have hb (n : ℕ) : (∫ u, ‖F n u‖) ≤ r^(n+1) := by
    have he : (fun u => ‖F n u‖) = F n := by
      funext u
      exact Real.norm_of_nonneg (hp n u)
    rw [he]
    exact ((horizon_term_control hν hV hpos (n+1)).2 X).2
  have hsum : Summable (fun n => ∫ u, ‖F n u‖) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _)) hb
      ((summable_nat_add_iff 1).mpr hgeom)
  have hswap := integral_tsum_of_summable_integral_norm hi hsum
  have hseries : Summable (fun n => horizonTerm V ν n X) :=
    Summable.of_norm_bounded _ hgeom (fun n => by
      rw [Real.norm_of_nonneg ((horizon_term_control hν hV hpos n).2 X).1]
      exact ((horizon_term_control hν hV hpos n).2 X).2)
  unfold horizonEnvelope
  rw [hseries.tsum_eq_zero_add]
  change 1+(∑' n, ∫ u, F n u) = _
  rw [hswap]
  simp only [F,tsum_mul_left]

/-- Exact source form: support and normalization are proved, not postulated. -/
theorem horizon_envelope_equation_Iic {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) (X : ℝ) :
    horizonEnvelope V ν X = 1+(1/ν)*∫ u in Iic X,
      (1-exp (-ν*(X-u)))*V u*horizonEnvelope V ν u := by
  rw [horizon_envelope_equation hν hV hpos hsmall X]
  congr 1
  have hs : (∫ u in Iic X, horizonKernel ν X u*V u*horizonEnvelope V ν u) =
      ∫ u, horizonKernel ν X u*V u*horizonEnvelope V ν u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have hx : X ≤ u := le_of_lt (lt_of_not_ge hu)
      rw [horizon_kernel_right hν hx]
      ring)
  rw [←hs,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  rw [horizon_kernel_left hν hu]
  ring

/-- Unit horizon normalization follows by dominated convergence as X->-infty. -/
theorem horizon_envelope_atBot {ν : ℝ} {V : ℝ → ℝ}
    (hν : 0 < ν) (hV : Integrable V) (hpos : ∀ u, 0 ≤ V u)
    (hsmall : potentialMass V < ν) : Tendsto (horizonEnvelope V ν) atBot (𝓝 1) := by
  let A := (1-potentialMass V/ν)⁻¹
  let F : ℝ → ℝ → ℝ := fun X u => horizonKernel ν X u*V u*horizonEnvelope V ν u
  have hc := horizon_envelope_control hν hV hpos hsmall
  have hb (u : ℝ) : |horizonEnvelope V ν u| ≤ A := by
    rw [abs_of_nonneg (by linarith [(hc.2 u).1])]
    exact (hc.2 u).2
  have hA : 0 ≤ A := by
    have hh : potentialMass V/ν < 1 := (div_lt_one hν).mpr hsmall
    dsimp [A]
    exact inv_nonneg.mpr (by linarith)
  have hm (X : ℝ) : AEStronglyMeasurable (F X) := by
    have hK : Continuous (fun u => horizonKernel ν X u) := by unfold horizonKernel; fun_prop
    exact (hK.aestronglyMeasurable.mul hV.aestronglyMeasurable).mul hc.1.aestronglyMeasurable
  have hbound (X u : ℝ) : ‖F X u‖ ≤ (A/ν)*|V u| := by
    dsimp [F]
    rw [abs_mul,abs_mul,abs_of_nonneg (horizon_kernel_bounds hν X u).1]
    calc
      _ ≤ ((1/ν)*|V u|)*A :=
        mul_le_mul (mul_le_mul_of_nonneg_right (horizon_kernel_bounds hν X u).2 (abs_nonneg _))
          (hb u) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim (u : ℝ) : Tendsto (fun X => F X u) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot u] with X hX
    dsimp [F]
    rw [horizon_kernel_right hν hX]
    ring
  have hI := tendsto_integral_filter_of_dominated_convergence (fun u => (A/ν)*|V u|)
    (Eventually.of_forall hm) (Eventually.of_forall (fun X => Eventually.of_forall (hbound X)))
    (hV.abs.const_mul _) (Eventually.of_forall hlim)
  simp only [integral_zero] at hI
  have h := hI.const_add 1
  simp only [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun X => (horizon_envelope_equation hν hV hpos hsmall X).symm)
end RWZ
