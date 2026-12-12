import RWZ.GeneralASStokesContourPhysicalPrimitive
import RWZ.GeneralASStokesContourDownVariation
import RWZ.GeneralASStokesContourWronskian

namespace RWZ
open Set Filter Metric MeasureTheory ExteriorCollar
open scoped Topology Interval
set_option maxHeartbeats 2000000

noncomputable def gascBankPrimitiveLimit (ell:ℕ) (σ:ℝ) : ℂ :=
  gascPhysicalPrimitive ell (base 1 bankDerivativeHeight σ)+gascFarJetW ell σ 0/(removableASIndex ell:ℂ)

/-- Actual radial-primitive limit on each decaying physical ray. Its
constant is derived from the ACTUAL frequency variation and convergent
improper integral, never supplied as a continuation/Stokes premise. -/
theorem gasc_actual_primitive_limit (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    Tendsto (fun t:ℝ => gascRadialPrimitive ell (strengthContourRho σ t)) atTop
      (𝓝 (gascBankPrimitiveLimit ell σ)) := by
  let f := fun t:ℝ => (gascFar ell σ t (waeAS ell))^2
  have hi : IntegrableOn f (Ioi 0) := by
    simpa only [f,pow_two] using gasc_product_integrable ell hell hσ (by simp : (waeAS ell)∈closedBall (waeAS ell) (1/8:ℝ))
  have hc : Continuous f := (gasc_far_value_continuous ell hell hσ (by simp)).pow 2
  have hbase : strengthContourPoint σ 0=base 1 bankDerivativeHeight σ := by simp [strengthContourPoint,point,base]
  have he (T:ℝ) (hT:0≤T) : gascPhysicalPrimitive ell (strengthContourPoint σ T)=
      gascPhysicalPrimitive ell (base 1 bankDerivativeHeight σ)+
        speed bankDerivativeTilt σ*(∫u in (0:ℝ)..T,f u) := by
    have hcc : Continuous (fun u => speed bankDerivativeTilt σ*f u) := continuous_const.mul hc
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => gasc_physical_far_derivative ell hell hσ
        (by rw [uIcc_of_le hT] at hu; exact hu.1)) (hcc.intervalIntegrable (μ:=volume) 0 T)
    rw [intervalIntegral.integral_const_mul,hbase] at hh
    linear_combination -hh
  have hI := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hr := (tendsto_const_nhds (x:=gascPhysicalPrimitive ell (base 1 bankDerivativeHeight σ))).add
    (hI.const_mul (speed bankDerivativeTilt σ))
  change Tendsto (fun t:ℝ => gascPhysicalPrimitive ell (strengthContourPoint σ t)) atTop _
  have hJ := gasc_actual_far_jet_integral ell hell hσ
  rw [←gasc_frequency_center ell] at hJ
  change gascFarJetW ell σ 0=(removableASIndex ell:ℂ)*speed bankDerivativeTilt σ*(∫u in Ioi (0:ℝ),f u) at hJ
  unfold gascBankPrimitiveLimit
  rw [hJ]
  convert hr.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun T hT => (he T hT).symm)) using 1
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  field_simp [hn]
  <;> ring

theorem gasc_actual_down_primitive (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    gascPhysicalPrimitive ell (base 1 bankDerivativeHeight σ)-gascPhysicalPrimitive ell 1 =
      ExteriorJost.speed σ*(∫t in Icc (0:ℝ) bankDerivativeHeight,(gascDown ell σ t (waeAS ell)).1^2) := by
  have hc : Continuous (fun t => (gascDown ell σ t (waeAS ell)).1^2) :=
    (continuous_fst.comp (gasc_down_continuous ell hell hσ (wae_as_nonzero ell hell))).pow 2
  have hcc : Continuous (fun t => -ExteriorJost.speed σ*(gascDown ell σ t (waeAS ell)).1^2) :=
    continuous_const.mul hc
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => gasc_physical_down_derivative ell hell hσ
      (by rw [uIcc_of_le bank_derivative_height_positive.le] at ht; exact ht.1))
    (hcc.intervalIntegrable (μ:=volume) 0 bankDerivativeHeight)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le bank_derivative_height_positive.le,
    ←integral_Icc_eq_integral_Ioc,descent_endpoint] at hh
  have hbase : descentPoint 1 bankDerivativeHeight σ 0=base 1 bankDerivativeHeight σ := by simp [descentPoint]
  rw [hbase] at hh
  linear_combination hh

theorem gasc_actual_bank_primitive (ell:ℕ) (hell:2≤ell) (σ:ℝ) (hσ:σ=1 ∨ σ=-1) :
    gascBankPrimitiveLimit ell σ=gascPhysicalPrimitive ell 1+
      gascDownJetW ell σ bankDerivativeHeight/(removableASIndex ell:ℂ) := by
  have hp := gasc_actual_down_primitive ell hell hσ
  have hd := gasc_actual_down_jet_integral ell hell hσ
  rw [←gasc_frequency_center ell] at hd
  dsimp [gascBankPrimitiveLimit]
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  field_simp [hn]
  linear_combination (removableASIndex ell:ℂ)*hp-hd


theorem gasc_down_anchor_jet_W (ell:ℕ) (hell:2≤ell) {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    gascDownJetW ell σ bankDerivativeHeight=
      wronskian (asOutgoingReal ell 1) (deriv (asOutgoingReal ell) 1)
        (gascUPJet ell σ 1).1 (gascUPJet ell σ 1).2 := by
  have he : gascDown ell σ bankDerivativeHeight=
      (fun s => bankDerivativeUPState .axial ell σ s 1) := funext (gasc_down_anchor ell hell σ)
  rw [gascDownJetW,he]
  dsimp only
  rw [wae_up_germ_at_AS .axial ell hell hσ,waeAS,
    as_outgoing_actual_global_state ell hell hσ]
  rfl

theorem gasc_down_bank_difference (ell:ℕ) (hell:2≤ell) :
    gascDownJetW ell 1 bankDerivativeHeight-gascDownJetW ell (-1) bankDerivativeHeight=
      (removableASIndex ell:ℂ)*Complex.I*(gascQPrime ell:ℂ) := by
  rw [gasc_down_anchor_jet_W ell hell (Or.inl rfl),gasc_down_anchor_jet_W ell hell (Or.inr rfl)]
  have hh := gasc_actual_jet_W ell hell 1
  dsimp [wronskian] at hh ⊢
  linear_combination hh

/-- Actual frequency normalization of the two incoming path constants. -/
theorem gasc_actual_q_primitive (ell:ℕ) (hell:2≤ell) :
    gascBankPrimitiveLimit ell 1-gascBankPrimitiveLimit ell (-1)=Complex.I*(gascQPrime ell:ℂ) := by
  rw [gasc_actual_bank_primitive ell hell 1 (Or.inl rfl),
    gasc_actual_bank_primitive ell hell (-1) (Or.inr rfl)]
  have hh := gasc_down_bank_difference ell hell
  have hn : (removableASIndex ell:ℂ)≠0 := by exact_mod_cast (removable_as_index_positive ell hell).ne'
  field_simp [hn]
  linear_combination hh

end RWZ
