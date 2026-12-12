import RWZ.HorizonArcPhysical
import RWZ.LambertGlobalBound
import RWZ.ExteriorInversePeriod

/-! Actual horizon-sheet potential on a spatial period. Existing Laurent
and Poisson instruments are reused; no period-integral estimate is a premise.
This is a spatial estimate, not the spectral monodromy or matching theorem. -/
namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

private theorem horizon_period_weighted_to_square (f α z : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hα : ‖α‖ ≤ 1) (hz : ‖z‖ < 1)
    (hb : ‖1-z‖*sqrt ‖1-z‖*‖f-α*z/(1-z)^2‖ ≤ M) :
    ‖f‖ ≤ (2*M+1)/‖1-z‖^2 := by
  have hz1 : 1-z ≠ 0 := by
    intro he
    have hh : z = 1 := by linear_combination -he
    rw [hh,norm_one] at hz
    exact (lt_irrefl _ hz)
  have hn : 0 < ‖1-z‖ := norm_pos_iff.mpr hz1
  have hu : ‖1-z‖ ≤ 2 := by
    have ht := norm_sub_le (1:ℂ) z
    norm_num only [norm_one] at ht
    linarith
  have hs : sqrt ‖1-z‖ ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hrem : ‖1-z‖^2*‖f-α*z/(1-z)^2‖ ≤ 2*M := by
    calc
      _ = sqrt ‖1-z‖*(‖1-z‖*sqrt ‖1-z‖*‖f-α*z/(1-z)^2‖) := by
        linear_combination -(‖1-z‖*‖f-α*z/(1-z)^2‖)*(sq_sqrt hn.le)
      _ ≤ sqrt ‖1-z‖*M := mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hM
  have hid : (1-z)^2*f = (1-z)^2*(f-α*z/(1-z)^2)+α*z := by
    field_simp [hz1] <;> ring
  have hclear : ‖1-z‖^2*‖f‖ ≤ 2*M+1 := by
    calc
      _ = ‖(1-z)^2*f‖ := by rw [norm_mul,norm_pow]
      _ ≤ ‖(1-z)^2*(f-α*z/(1-z)^2)‖+‖α*z‖ := by rw [hid]; exact norm_add_le _ _
      _ = ‖1-z‖^2*‖f-α*z/(1-z)^2‖+‖α‖*‖z‖ := by rw [norm_mul,norm_mul,norm_pow]
      _ ≤ 2*M+1 := by
        have hm := mul_le_mul hα hz.le (norm_nonneg _) zero_le_one
        linarith
  exact (le_div_iff₀ (sq_pos_of_pos hn)).mpr (by nlinarith)

theorem horizon_period_physical_majorant (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖horizonArcPotentialSeries p ell z‖ ≤ C/‖1-z‖^2 := by
  cases p with
  | axial =>
    obtain ⟨M,hM,hb⟩ := physical_rw_global_weighted_bound (multipoleL ell)
    refine ⟨2*M+1,by linarith,?_⟩
    intro z hz
    exact horizon_period_weighted_to_square _ (3/4) z M hM (by norm_num [norm_div]) hz (hb z hz)
  | polar =>
    have hlam : 0 < (multipoleL ell-2)/2 := by
      have h := multipole_L_bound ell hell
      linarith
    obtain ⟨M,hM,hb⟩ := physical_zerilli_global_weighted_bound hlam
    refine ⟨2*M+1,by linarith,?_⟩
    intro z hz
    exact horizon_period_weighted_to_square _ (-1/4) z M hM (by norm_num [norm_div]) hz (hb z hz)

noncomputable def horizonPeriodArgument (h t : ℝ) : ℂ :=
  -Complex.exp (((-h:ℝ):ℂ)+(t:ℂ)*Complex.I)

noncomputable def horizonPeriodPotential (p : Parity) (ell : ℕ) (h t : ℝ) : ℂ :=
  horizonArcPotentialSeries p ell (horizonPeriodArgument h t)

noncomputable def horizonPeriodMajorant (h t : ℝ) : ℝ :=
  (‖1+circleMap 0 (Real.exp (-h)) t‖^2)⁻¹

theorem horizon_period_argument_norm (h t : ℝ) :
    ‖horizonPeriodArgument h t‖ = Real.exp (-h) := by
  simp [horizonPeriodArgument,Complex.norm_exp]

theorem horizon_period_majorant_exterior (h t : ℝ) :
    horizonPeriodMajorant h t = (Real.exp h)^2*exteriorPoissonMajorant h t := by
  rw [exterior_majorant_disk]
  unfold horizonPeriodMajorant
  rw [←mul_assoc,←mul_pow,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  simp

theorem horizon_period_majorant_continuous {h : ℝ} (hh : 0 < h) :
    Continuous (horizonPeriodMajorant h) := by
  have he : horizonPeriodMajorant h = fun t => (Real.exp h)^2*exteriorPoissonMajorant h t :=
    funext (horizon_period_majorant_exterior h)
  rw [he]
  exact continuous_const.mul (exterior_majorant_continuous hh)

theorem horizon_period_majorant_even (h t : ℝ) :
    horizonPeriodMajorant h (-t) = horizonPeriodMajorant h t := by
  rw [horizon_period_majorant_exterior,horizon_period_majorant_exterior,
    exterior_majorant_even]

private theorem horizon_period_pointwise (p : Parity) (ell : ℕ) (C h : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖horizonArcPotentialSeries p ell z‖ ≤ C/‖1-z‖^2)
    (hh : 0 < h) (t : ℝ) :
    ‖horizonPeriodPotential p ell h t‖ ≤ C*horizonPeriodMajorant h t := by
  have hz : ‖horizonPeriodArgument h t‖ < 1 := by
    rw [horizon_period_argument_norm]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h := hb _ hz
  unfold horizonPeriodPotential
  convert h using 1
  simp only [horizonPeriodArgument,exterior_exp_circle,horizonPeriodMajorant,
    sub_neg_eq_add,div_eq_mul_inv]

theorem horizon_period_majorant_integral {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (∫ t in (0:ℝ)..2*π, horizonPeriodMajorant h t) ≤ Real.exp 2*π/h := by
  simp_rw [horizon_period_majorant_exterior]
  rw [intervalIntegral.integral_const_mul]
  have he : (Real.exp h)^2 ≤ Real.exp 2 := by
    rw [pow_two,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (Real.exp h)^2*(π/h) :=
      mul_le_mul_of_nonneg_left (exterior_majorant_period_bound hh) (sq_nonneg _)
    _ ≤ Real.exp 2*(π/h) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

theorem horizon_period_potential_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h : ℝ} (hh : 0 < h) : Continuous (horizonPeriodPotential p ell h) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hz : ‖horizonPeriodArgument h t‖ < 1 := by
    rw [horizon_period_argument_norm]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  exact (horizon_arc_input_analytic p ell hell _ (by simpa using hz)).continuousAt.comp
    (by unfold horizonPeriodArgument; fun_prop)

/-- The actual RW and Zerilli potentials have an integrable spatial-period
norm bounded by C/h. Constants depend only on the fixed parity/multipole.
No sum of absolute Taylor coefficients is substituted for this integral. -/
theorem horizon_period_physical_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      IntervalIntegrable (fun t => ‖horizonPeriodPotential p ell h t‖) volume 0 (2*π) ∧
      (∫ t in (0:ℝ)..2*π, ‖horizonPeriodPotential p ell h t‖) ≤ K/h := by
  obtain ⟨C,hC,hb⟩ := horizon_period_physical_majorant p ell hell
  refine ⟨C*Real.exp 2*π,by positivity,?_⟩
  intro h hh hh1
  have hcont := (horizon_period_potential_continuous p ell hell hh).norm
  have hm := horizon_period_majorant_continuous hh
  refine ⟨hcont.intervalIntegrable 0 (2*π),?_⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..2*π, C*horizonPeriodMajorant h t := by
      apply intervalIntegral.integral_mono_on (by positivity)
        (hcont.intervalIntegrable _ _) ((continuous_const.mul hm).intervalIntegrable _ _)
      intro t _
      exact horizon_period_pointwise p ell C h hb hh t
    _ = C*(∫ t in (0:ℝ)..2*π, horizonPeriodMajorant h t) := intervalIntegral.integral_const_mul _ _
    _ ≤ C*(Real.exp 2*π/h) := mul_le_mul_of_nonneg_left (horizon_period_majorant_integral hh hh1) hC.le
    _ = _ := by ring

/-- The clockwise spatial period has the same integrated bound. This uses
the even scalar majorant; no conjugation or periodic exterior inverse is
assumed for the actual potential. -/
theorem horizon_period_physical_clockwise_integral (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      IntervalIntegrable (fun t => ‖horizonPeriodPotential p ell h (-t)‖) volume 0 (2*π) ∧
      (∫ t in (0:ℝ)..2*π, ‖horizonPeriodPotential p ell h (-t)‖) ≤ K/h := by
  obtain ⟨C,hC,hb⟩ := horizon_period_physical_majorant p ell hell
  refine ⟨C*Real.exp 2*π,by positivity,?_⟩
  intro h hh hh1
  have hcont : Continuous (fun t => ‖horizonPeriodPotential p ell h (-t)‖) :=
    (horizon_period_potential_continuous p ell hell hh).norm.comp continuous_neg
  have hm := horizon_period_majorant_continuous hh
  refine ⟨hcont.intervalIntegrable _ _,?_⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..2*π, C*horizonPeriodMajorant h t := by
      apply intervalIntegral.integral_mono_on (by positivity)
        (hcont.intervalIntegrable _ _) ((continuous_const.mul hm).intervalIntegrable _ _)
      intro t _
      simpa only [horizon_period_majorant_even] using horizon_period_pointwise p ell C h hb hh (-t)
    _ = C*(∫ t in (0:ℝ)..2*π, horizonPeriodMajorant h t) := intervalIntegral.integral_const_mul _ _
    _ ≤ C*(Real.exp 2*π/h) := mul_le_mul_of_nonneg_left (horizon_period_majorant_integral hh hh1) hC.le
    _ = _ := by ring

end RWZ
