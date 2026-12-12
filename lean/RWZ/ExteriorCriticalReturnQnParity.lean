import RWZ.ExteriorCriticalReturnQnRW

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric
open scoped Topology

theorem qn_parity_factor {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    |(γ-ν)/(γ+ν)| ≤ 1 ∧ |(γ-ν)/(γ+ν)+1| ≤ 2*γ/ν := by
  have hd : 0 < γ+ν := add_pos hγ hν
  constructor
  · rw [abs_div,abs_of_pos hd]
    apply (div_le_one hd).mpr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he : (γ-ν)/(γ+ν)+1=2*γ/(γ+ν) := by field_simp; ring
    rw [he,abs_of_pos (div_pos (by positivity) hd)]
    exact div_le_div_of_nonneg_left (by positivity) hν (by linarith)

theorem actual_z_qn_asymptotic (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ ν0 C : ℝ, 0 < ν0 ∧ 0 < C ∧ ∀ ν : ℝ, ν0 ≤ ν →
      |niaStrengthReal .polar ell ν+4*Real.cos (2*Real.pi*ν)| ≤ C/sqrt ν := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_rw_qn_asymptotic ell hell
  let γ := darbouxGamma (multipoleL ell)
  have hγ : 0 < γ := exterior_parity_gamma_positive ell hell
  refine ⟨max R0 1,C+8*γ,lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro ν hν
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  have hνp : 0 < ν := by linarith
  have he := hb ν ((le_max_left _ _).trans hν)
  have hr := qn_parity_factor hγ hνp
  let r := (γ-ν)/(γ+ν)
  let q0 := 4*Real.cos (2*Real.pi*ν)
  have hq0 : |q0| ≤ 4 := by
    dsimp [q0]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    nlinarith only [Real.abs_cos_le_one (2*Real.pi*ν)]
  have hid : niaStrengthReal .polar ell ν+q0 =
      r*(niaStrengthReal .axial ell ν-q0)+(r+1)*q0 := by
    rw [exterior_parity_nia_strength ell hell hνp]
    dsimp [r,γ]
    ring
  change |niaStrengthReal .polar ell ν+q0| ≤ _
  rw [hid]
  have hs : sqrt ν ≤ ν := by nlinarith only [sq_sqrt hνp.le,sqrt_nonneg ν,hν1]
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2*γ by positivity) (sqrt_pos.mpr hνp) hs
  calc
    _ ≤ |r*(niaStrengthReal .axial ell ν-q0)|+|(r+1)*q0| := abs_add_le _ _
    _ ≤ 1*(C/sqrt ν)+(2*γ/ν)*4 := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hr.1 he (abs_nonneg _) (by norm_num))
        (mul_le_mul hr.2 hq0 (abs_nonneg _) (by positivity))
    _ ≤ C/sqrt ν+(2*γ/sqrt ν)*4 := by nlinarith only [hdiv]
    _ = _ := by ring

/-- BOTH actual parities, with the physical Z sign. Every sufficiently large
REAL nu is included. There is no matching/strength premise or lattice hole. -/
theorem actual_qn_asymptotic (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ ν0 C : ℝ, 0 < ν0 ∧ 0 < C ∧ ∀ ν : ℝ, ν0 ≤ ν →
      |niaStrengthReal p ell ν-4*RightJost.piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)| ≤ C/sqrt ν := by
  cases p
  · simpa only [RightJost.piaEndpointParityPhase,mul_one] using actual_rw_qn_asymptotic ell hell
  · simpa only [RightJost.piaEndpointParityPhase,mul_neg,mul_one,neg_mul,sub_neg_eq_add] using
      actual_z_qn_asymptotic ell hell

end RWZ.ExteriorCriticalReturn
