import RWZ.NIAHighFrequencyParityRate

/-! Parameterized consumer of the SAME frozen density stability theorem.
RW strict proofs remain byte-for-byte frozen. Physical Z row and incidence
inputs are supplied by the actual Darboux consumers, never copied signs.
-/
namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem density_error_of_weighted_horizon_parity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y νH Cx Cy : ℝ} (hCx : 0≤Cx) (hCy : 0≤Cy)
    (hx : ∀ ν : ℝ, νH≤ν →
      ‖(spatialWeight ν X:ℂ)*normalizedH p ell hell ν X (-(ν:ℂ))-
        (dominantWave p X (2*Real.pi*ν):ℂ)‖≤Cx/Real.sqrt ν)
    (hy : ∀ ν : ℝ, νH≤ν →
      ‖(spatialWeight ν Y:ℂ)*normalizedH p ell hell ν Y (-(ν:ℂ))-
        (dominantWave p Y (2*Real.pi*ν):ℂ)‖≤Cy/Real.sqrt ν) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν → ∀ T : ℝ,
      ‖actualTimeDensity p ell hell ν X Y T-dominantTimeModel p ν X Y T‖≤
        C/(ν*Real.sqrt ν)*Real.exp (-ν*(T-spatialBudget X Y)) := by
  obtain ⟨νq,Cq,hνq,hCq,hq⟩ := ExteriorCriticalReturn.actual_qn_asymptotic p ell hell
  obtain ⟨νa,Ca,hνa,hCa,ha⟩ := actual_denominator p ell hell
  let K := 4*(Cq*(2+Cx)*(2+Cy)+4*(Cx*(2+Cy)+2*Cy))+320*Ca
  let C := K/(4*Real.pi)
  let ν0 := max νq (max νa (max νH (max 1 (Ca^2))))
  refine ⟨ν0,C,lt_of_lt_of_le hνq (le_max_left _ _),by dsimp [C,K];positivity,?_⟩
  intro ν hν T
  have hnq : νq≤ν := (le_max_left _ _).trans hν
  have hna : νa≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans hν)
  have hnH : νH≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν))
  have hn1 : 1≤ν := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν)))
  have hnCa : Ca^2≤ν := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hν)))
  have hnp : 0<ν := zero_lt_one.trans_le hn1
  have hsp : 0<Real.sqrt ν := Real.sqrt_pos.mpr hnp
  have hs1 : 1≤Real.sqrt ν := (Real.one_le_sqrt).mpr hn1
  have hε : 0≤1/Real.sqrt ν := by positivity
  have hε1 : 1/Real.sqrt ν≤1 := (div_le_one hsp).mpr hs1
  have hCaRatio : Ca/Real.sqrt ν≤1 := by
    apply (div_le_one hsp).mpr
    nlinarith [Real.sq_sqrt hnp.le]
  let A := normalizedA p ell hell 1 ν (-(ν:ℂ))
  let B := modelWaveDenominator (2*Real.pi*ν)
  have hB : 1≤‖B‖ := model_wave_denominator_lower _
  have hBu : ‖B‖≤2 := by
    have hb := (model_denominator_bounds (2*Real.pi*ν)).2
    rw [←model_wave_denominator_norm] at hb
    change ‖B‖^2≤4 at hb
    nlinarith [norm_nonneg B]
  have he : ‖A-B‖≤Ca*(1/Real.sqrt ν) := by simpa only [mul_one_div,A,B] using (ha ν hna).1
  have hA : 1/2≤‖A‖ := (ha ν hna).2.1
  have hAu : ‖A‖≤3 := by
    have ht := norm_add_le (A-B) B
    rw [sub_add_cancel] at ht
    have her := (ha ν hna).1.trans hCaRatio
    change ‖A-B‖≤1 at her
    linarith
  have hqc : |niaStrengthReal p ell ν-
      4*RightJost.piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq*(1/Real.sqrt ν) := by
    simpa only [mul_one_div] using hq ν hnq
  have hxx := hx ν hnH
  have hyy := hy ν hnH
  have hxb : ‖(dominantWave p X (2*Real.pi*ν):ℂ)‖≤2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (dominant_wave_bound p X (2*Real.pi*ν)).trans (by norm_num : (1:ℝ)≤2)
  have hyb : ‖(dominantWave p Y (2*Real.pi*ν):ℂ)‖≤2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (dominant_wave_bound p Y (2*Real.pi*ν)).trans (by norm_num : (1:ℝ)≤2)
  have herr := gap_density_stability hnp hε hε1 hCq.le hCx hCy hqc
    (by simpa only [mul_one_div] using hxx) (by simpa only [mul_one_div] using hyy) he
    (RightJost.pia_endpoint_leading_abs p ν) hxb hyb hA hB hAu hBu
  rw [actual_time_density_weights,dominantTimeModel,←gap_density_dominant_model,
    ←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _≤Real.exp (-ν*(T-spatialBudget X Y))*(K*(1/Real.sqrt ν)/(4*Real.pi*ν)) :=
      mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le
    _=_ := by dsimp [C];ring

/-- Actual BOTH-parity full density rate, ALL high real frequencies and
all six strict nonzero spatial orderings. No physical error premise. -/
theorem actual_density_rate (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν → ∀ T : ℝ,
      ‖actualTimeDensity p ell hell ν X Y T-dominantTimeModel p ν X Y T‖≤
        C/(ν*Real.sqrt ν)*Real.exp (-ν*(T-spatialBudget X Y)) := by
  obtain ⟨νx,Cx,hνx,hCx,hx⟩ := actual_weighted_horizon p ell hell hX
  obtain ⟨νy,Cy,hνy,hCy,hy⟩ := actual_weighted_horizon p ell hell hY
  exact density_error_of_weighted_horizon_parity p ell hell (νH:=max νx νy) hCx.le hCy.le
    (fun ν hν => hx ν ((le_max_left _ _).trans hν))
    (fun ν hν => hy ν ((le_max_right _ _).trans hν))

end RWZ.NIAHighFrequency
