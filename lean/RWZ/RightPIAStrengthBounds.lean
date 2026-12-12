import RWZ.RightPIAStrengthGreen

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

noncomputable def piaCollarConstant (C : ℝ) : ℝ :=
  Real.exp C*Real.exp 1*(1+C)

theorem pia_actual_collar_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ B : ℝ, 0 < B ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ‖value p ell σ (-(ν:ℂ)) (1/ν)‖ ≤ B ∧
        ‖first p ell σ (-(ν:ℂ)) (1/ν)/(ν:ℂ)‖ ≤ B := by
  obtain ⟨C,hC,hb⟩ := physical_outgoing_state_bound p ell hell
  refine ⟨piaCollarConstant C,by unfold piaCollarConstant; positivity,?_⟩
  intro ν hν σ hσ
  have hνp : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hh : 0 < 1/ν := by positivity
  have hh1 : 1/ν ≤ 1 := (div_le_one hνp).mpr hν
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hνp.ne')
  have hd : 0 ≤ (damping (-(ν:ℂ)) σ).re := by
    simpa only [Complex.ofReal_neg] using
      (show 0 ≤ (damping ((-ν:ℝ):ℂ) σ).re by rw [real_parameter_damping])
  have hearg : -(-(ν:ℂ))*exteriorRayPoint (1/ν) 0 σ 0 = 1 := by
    simp only [neg_neg,exteriorRayPoint,zero_mul,mul_zero,add_zero,Complex.ofReal_div,Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hνp.ne']
  have hn : ‖-(ν:ℂ)‖ = ν := by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp]
  have hmass : C/(‖-(ν:ℂ)‖*(1/ν)) = C := by rw [hn]; field_simp
  have hb0 := hb (1/ν) σ (-(ν:ℂ)) 0 hh hh1 hσ hs hd
  rw [hearg,hmass] at hb0
  have hev : Complex.exp (1:ℂ) = (Real.exp 1:ℂ) := (Complex.ofReal_exp 1).symm
  rw [hev] at hb0
  have hv := (value_eq_outgoing p ell σ (-(ν:ℂ)) (1/ν))
  have hp := (spatial_jost_derivative_ray p ell hell hh hσ hs hd 0).deriv
  have hx : exteriorRayPoint (1/ν) 0 σ 0 = ((1/ν:ℝ):ℂ) := by simp [exteriorRayPoint]
  rw [hx] at hp
  change first p ell σ (-(ν:ℂ)) (1/ν) = _ at hp
  have hE : 0 < Real.exp (1:ℝ) := Real.exp_pos _
  have hEC : 0 < Real.exp C := Real.exp_pos _
  constructor
  · rw [hv]
    have hh0 := hb0.1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE] at hh0
    have hb1 := (div_le_iff₀ hE).mp hh0
    apply hb1.trans
    unfold piaCollarConstant
    exact le_mul_of_one_le_right (mul_nonneg hEC.le hE.le) (by linarith only [hC])
  · rw [hp,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp]
    have hh0 := hb0.2
    simp only [neg_neg,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hνp,abs_of_pos hE] at hh0
    have hb1 := (div_le_iff₀ (mul_pos hνp hE)).mp hh0
    apply (div_le_iff₀ hνp).mpr
    dsimp [piaCollarConstant]
    nlinarith only [hb1]

theorem normalized_pair_bound {s D Dp U Up : ℂ} {B : ℝ}
    (hs : s ≠ 0) (hB : 0 ≤ B) (hD : ‖D‖ ≤ B) (hDp : ‖Dp/s‖ ≤ B)
    (hU : ‖U‖ ≤ B) (hUp : ‖Up/s‖ ≤ B) :
    ‖RWZ.wronskian D Dp U Up/(-2*s)‖ ≤ B^2 := by
  have he : RWZ.wronskian D Dp U Up/(-2*s) =
      (-1/2:ℂ)*(D*(Up/s)-U*(Dp/s)) := by
    unfold RWZ.wronskian
    field_simp [hs]
    ring
  rw [he,norm_mul]
  norm_num only [norm_div,norm_neg,norm_one,Complex.norm_ofNat]
  calc
    _ ≤ (1/2:ℝ)*(‖D*(Up/s)‖+‖U*(Dp/s)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = (1/2:ℝ)*(‖D‖*‖Up/s‖+‖U‖*‖Dp/s‖) := by rw [norm_mul,norm_mul]
    _ ≤ (1/2:ℝ)*(B*B+B*B) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hD hUp (norm_nonneg _) hB)
        (mul_le_mul hU hDp (norm_nonneg _) hB)) (by norm_num)
    _ = B^2 := by ring

theorem pia_strength_uniform_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ ν : ℝ, 1 ≤ ν → ‖piaStrength p ell ν‖ ≤ Q := by
  obtain ⟨B,hB,hrows⟩ := pia_actual_collar_rows p ell hell
  refine ⟨B^2,pow_pos hB _,?_⟩
  intro ν hν
  have hνp : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  rw [pia_strength_at p ell hell hνp (by positivity : (0:ℝ) < 1/ν)]
  exact normalized_pair_bound (Complex.ofReal_ne_zero.mpr hνp.ne') hB.le
    (hrows ν hν 1 (Or.inl rfl)).1 (hrows ν hν 1 (Or.inl rfl)).2
    (hrows ν hν (-1) (Or.inr rfl)).1 (hrows ν hν (-1) (Or.inr rfl)).2

end RWZ.RightJost
