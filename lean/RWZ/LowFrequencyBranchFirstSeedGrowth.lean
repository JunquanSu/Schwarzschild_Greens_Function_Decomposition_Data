import RWZ.LowFrequencyBranchFirstSeedBaseBound

namespace RWZ.LowFrequencyBranchFirst.SeedBasis
open Set Filter
open scoped Topology

private theorem cancel_power (a b x : ℝ) (n : ℕ) (hx : x≠0) :
    (a*x^n)*(b/x^n)=a*b := by
  calc
    _ = (a*b)*x^n/x^n := by ring
    _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero _ hx)

/-- The growing anchor coefficients cancel the genuine decaying basis
tails. The actual seed plus Log(rho) is uniformly bounded in the whole
spatial RHP exterior, including approaches to its imaginary sides. -/
theorem actual_seed_regular_part_bound (ell : ℕ) (hell : 2≤ell) (C : ℂ) :
    ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖Matched.spatialSeed ell C Z+Complex.log (exteriorAnalyticRho Z)‖≤D := by
  obtain ⟨R0,hR0,hbase⟩ := actual_base_primitive_uniform_bound ell hell
  obtain ⟨R1,T1,hR1,hT1,htail1⟩ := actual_first_basis_exterior_bound ell hell
  obtain ⟨R2,T2,hR2,hT2,htail2⟩ := actual_second_basis_exterior_bound ell hell
  obtain ⟨RG,hRG,hgeom⟩ := actual_seed_exterior_geometry
  obtain ⟨CB,CC,hCB,hCC,hanchor⟩ := actual_anchor_polynomial_growth (2*ell)
  let R := max (max R0 R1) (max R2 RG)
  let D := ‖C‖+2+CB*3^(2*ell+1)*T1+CC*3^(2*ell+2)*T2
  refine ⟨R,D,lt_of_lt_of_le hR0 ((le_max_left _ _).trans (le_max_left _ _)),
    by dsimp [D];positivity,fun Z hZ hnorm => ?_⟩
  have h0 := (le_max_left R0 R1).trans ((le_max_left _ _).trans hnorm)
  have h1 := (le_max_right R0 R1).trans ((le_max_left _ _).trans hnorm)
  have h2 := (le_max_left R2 RG).trans ((le_max_right _ _).trans hnorm)
  have hG := (le_max_right R2 RG).trans ((le_max_right _ _).trans hnorm)
  obtain ⟨hr,hupper,_hlog⟩ := hgeom Z hZ hG
  have hp : 0<‖Z‖ := (by linarith : (0:ℝ)<RG).trans_le hG
  have hB : ‖radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) 0‖≤
      (CB*3^(2*ell+1))*‖Z‖^(2*ell+1) := by
    exact (hanchor _ hr).1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hupper (2*ell+1)) hCB.le).trans_eq (by rw [mul_pow];ring))
  have hC : ‖SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho Z)-
      SpatialForcing.radialLogPrimitive (2*ell) 0‖≤(CC*3^(2*ell+2))*‖Z‖^(2*ell+2) := by
    exact (hanchor _ hr).2.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hupper (2*ell+2)) hCC.le).trans_eq (by rw [mul_pow];ring))
  have hterm1 : ‖(radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) 0)*
      (firstInfinity ell-basisPrimitive ell 2 (-1) 0 Z)‖≤CB*3^(2*ell+1)*T1 := by
    rw [norm_mul,norm_sub_rev (firstInfinity ell) (basisPrimitive ell 2 (-1) 0 Z)]
    exact (mul_le_mul hB (htail1 Z hZ h1) (norm_nonneg _) (by positivity)).trans_eq
      (cancel_power _ _ _ _ hp.ne')
  have hterm2 : ‖(SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho Z)-
      SpatialForcing.radialLogPrimitive (2*ell) 0)*(secondInfinity ell-basisPrimitive ell 0 0 (-2) Z)‖≤
      CC*3^(2*ell+2)*T2 := by
    rw [norm_mul,norm_sub_rev (secondInfinity ell) (basisPrimitive ell 0 0 (-2) Z)]
    exact (mul_le_mul hC (htail2 Z hZ h2) (norm_nonneg _) (by positivity)).trans_eq
      (cancel_power _ _ _ _ hp.ne')
  have hbase0 : ‖SpatialForcing.firstForcingInfinity ell 0-SpatialForcing.regularForcingPrimitive ell 0 Z‖≤2 := by
    rw [norm_sub_rev]
    exact hbase Z hZ h0
  rw [actual_seed_finite_formula ell hell C hZ]
  have he : seedFormula ell C Z+Complex.log (exteriorAnalyticRho Z)=
      C+(SpatialForcing.firstForcingInfinity ell 0-SpatialForcing.regularForcingPrimitive ell 0 Z)+
      (radialPrimitive (2*ell) (exteriorAnalyticRho Z)-radialPrimitive (2*ell) 0)*
        (firstInfinity ell-basisPrimitive ell 2 (-1) 0 Z)+
      (SpatialForcing.radialLogPrimitive (2*ell) (exteriorAnalyticRho Z)-
        SpatialForcing.radialLogPrimitive (2*ell) 0)*(secondInfinity ell-basisPrimitive ell 0 0 (-2) Z) := by
    dsimp [seedFormula]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add_left hbase0 _)) hterm1)) hterm2)

theorem actual_seed_uniform_log_growth (ell : ℕ) (hell : 2≤ell) (C : ℂ) :
    ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖Matched.spatialSeed ell C Z‖≤D*(1+Real.log (1+‖Z‖)) := by
  obtain ⟨R0,D,hR0,hD,hbound⟩ := actual_seed_regular_part_bound ell hell C
  obtain ⟨RG,hRG,hgeom⟩ := actual_seed_exterior_geometry
  refine ⟨max R0 RG,D+Real.log 3+Real.pi+1,lt_of_lt_of_le hR0 (le_max_left _ _),
    by positivity,fun Z hZ hnorm => ?_⟩
  have h0 := (le_max_left R0 RG).trans hnorm
  have hG := (le_max_right R0 RG).trans hnorm
  have hZp : 0<‖Z‖ := (by linarith : (0:ℝ)<RG).trans_le hG
  have hl := (hgeom Z hZ hG).2.2
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hZp.ne'] at hl
  have hn : 0≤Real.log (1+‖Z‖) := Real.log_nonneg (by linarith [norm_nonneg Z])
  have hmono : Real.log ‖Z‖≤Real.log (1+‖Z‖) := Real.log_le_log hZp (by linarith)
  have htri : ‖Matched.spatialSeed ell C Z‖≤
      ‖Matched.spatialSeed ell C Z+Complex.log (exteriorAnalyticRho Z)‖+
        ‖Complex.log (exteriorAnalyticRho Z)‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le
      (Matched.spatialSeed ell C Z+Complex.log (exteriorAnalyticRho Z))
      (Complex.log (exteriorAnalyticRho Z))
  have hb := hbound Z hZ h0
  have hlog3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith [Real.pi_pos]

/-- Actual forcing-limit consumer: one derived holomorphic spatial
seed with a whole-RHP exterior logarithmic bound. All final hypotheses
are physical; no desired seed regularity or matching is an input.
Uniform growth of the NONZERO-frequency seeds is a separate obligation. -/
theorem actual_common_forcing_seed (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,
      AnalyticOnNhd ℂ (Matched.spatialSeed ell C) {Z:ℂ | 0<Z.re} ∧
      (∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
        ‖Matched.spatialSeed ell C Z‖≤D*(1+Real.log (1+‖Z‖))) ∧
      ∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ t : ℝ,0≤t →
        Tendsto (fun ν : ℝ => Matched.actualForcing ell ν A σ t/(-(ν:ℂ))+
          (Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I) (𝓝[>] 0)
          (𝓝 (Matched.spatialSeed ell C (exteriorRayPoint A 0 σ t))) := by
  obtain ⟨C,hC⟩ := Matched.actual_forcing_first_limit ell hell
  exact ⟨C,actual_diagonal_seed_analytic ell hell C,actual_seed_uniform_log_growth ell hell C,hC⟩

end RWZ.LowFrequencyBranchFirst.SeedBasis
