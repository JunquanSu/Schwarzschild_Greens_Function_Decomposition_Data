import RWZ.RightDirectArcEnvelope
import RWZ.RightJostConnectionPhysical

namespace RWZ
open Real Complex Set Filter
open scoped Topology
open ExteriorJost

noncomputable def rightDirectArcBank (k : ℂ) : ℝ := if 0 ≤ k.re then 1 else -1

theorem right_direct_arc_bank_direction (k : ℂ) : rightDirectArcBank k = 1 ∨ rightDirectArcBank k = -1 := by
  unfold rightDirectArcBank
  split_ifs <;> simp

theorem right_direct_arc_damping_re (k : ℂ) (σ : ℝ) :
    (damping (-Complex.I*k) σ).re = σ*k.re := by
  simp [damping,speed,Complex.mul_re,Complex.mul_im]
  ring

theorem right_direct_arc_bank_damping (k : ℂ) :
    0 ≤ (damping (-Complex.I*k) (rightDirectArcBank k)).re := by
  rw [right_direct_arc_damping_re]
  unfold rightDirectArcBank
  split_ifs with h
  · simpa using h
  · simp only [neg_mul,one_mul]
    linarith

/-- D=value(-sigma,-s), U=value(sigma,s), with their actual exact W=-2s. -/
noncomputable def rightDirectArcSplit (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  RightJost.directSplit p ell σ s X Y

noncomputable def rightDirectArcSplitK (p : Parity) (ell : ℕ) (k : ℂ) (X Y : ℝ) : ℂ :=
  rightDirectArcSplit p ell (rightDirectArcBank k) (-Complex.I*k) X Y

theorem right_direct_arc_split_actual (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X Y : ℝ) :
    rightDirectArcSplit p ell σ s X Y = RightJost.directSplit p ell σ s X Y := rfl

/-- Identification as the actual direct component of MAIN's physical upper
split, without any connectionA nonvanishing or mass premise to supply. -/
theorem right_direct_arc_physical_split (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (k : ℂ) (hs : 0 < (-Complex.I*k).re) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    upperPhysicalKernel p ell hell (-Complex.I*k) hs X Y = rightDirectArcSplitK p ell k X Y+
      RightJost.reflectedSplit p ell hell (rightDirectArcBank k) (-Complex.I*k) X Y :=
  RightJost.physical_split p ell hell (right_direct_arc_bank_direction k) hs
    (right_direct_arc_bank_damping k) hX hY

theorem right_direct_arc_actual_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (k : ℂ) (hk : k ≠ 0) (X : ℝ) (hX : 0 < X) :
    RightJost.basisW p ell (rightDirectArcBank k) (-Complex.I*k) X = 2*Complex.I*k := by
  rw [RightJost.basisW_eq p ell hell (right_direct_arc_bank_direction k)
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk) (right_direct_arc_bank_damping k) hX]
  ring

/-- The actual source denominator is 2ik, proved from the constructed basis. -/
theorem right_direct_arc_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (k : ℂ) (hk : k ≠ 0) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    rightDirectArcSplitK p ell k X Y =
      RightJost.value p ell (-(rightDirectArcBank k)) (-(-Complex.I*k)) (min X Y)*
      RightJost.value p ell (rightDirectArcBank k) (-Complex.I*k) (max X Y)/
      RightJost.basisW p ell (rightDirectArcBank k) (-Complex.I*k) (min X Y) := by
  rw [right_direct_arc_actual_wronskian p ell hell k hk _ (lt_min hX hY)]
  unfold rightDirectArcSplitK rightDirectArcSplit RightJost.directSplit
  congr 1
  ring

noncomputable def rightDirectArcK (η : ℝ) (j : ℕ) (θ : ℝ) : ℂ :=
  (goodRadius j:ℂ)*Complex.exp ((η:ℂ)*Complex.I*(θ:ℂ))

noncomputable def rightDirectArcS (η : ℝ) (j : ℕ) (θ : ℝ) : ℂ :=
  -Complex.I*rightDirectArcK η j θ

theorem right_direct_arc_k_continuous (η : ℝ) (j : ℕ) : Continuous (rightDirectArcK η j) := by
  unfold rightDirectArcK
  fun_prop

theorem right_direct_arc_s_continuous (η : ℝ) (j : ℕ) : Continuous (rightDirectArcS η j) := by
  unfold rightDirectArcS
  exact continuous_const.mul (right_direct_arc_k_continuous η j)

theorem right_direct_arc_s_norm (η : ℝ) (j : ℕ) (θ : ℝ) :
    ‖rightDirectArcS η j θ‖ = goodRadius j := by
  simp [rightDirectArcS,rightDirectArcK,norm_mul,Complex.norm_exp,abs_of_pos (good_radius_positive j)]

theorem right_direct_arc_k_real {η : ℝ} (hη : η = 1 ∨ η = -1) (j : ℕ) (θ : ℝ) :
    (rightDirectArcK η j θ).re = goodRadius j*Real.cos θ := by
  rcases hη with rfl|rfl <;> simp [rightDirectArcK,Complex.mul_re,Complex.mul_im,Complex.exp_re,Real.cos_neg]

theorem right_direct_arc_s_real {η : ℝ} (hη : η = 1 ∨ η = -1) (j : ℕ) (θ : ℝ) :
    (rightDirectArcS η j θ).re = η*goodRadius j*Real.sin θ := by
  rcases hη with rfl|rfl <;> simp [rightDirectArcS,rightDirectArcK,Complex.mul_re,
    Complex.mul_im,Complex.exp_im,Real.sin_neg]
  <;> ring

/-- Exact dk/dtheta: upper eta=1 gives -s; lower eta=-1 gives +s. -/
theorem right_direct_arc_tangent (η : ℝ) (j : ℕ) (θ : ℝ) :
    HasDerivAt (rightDirectArcK η j) (-(η:ℂ)*rightDirectArcS η j θ) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp.const_mul ((η:ℂ)*Complex.I)).cexp).const_mul (goodRadius j:ℂ)
  convert h using 1
  simp only [rightDirectArcK,rightDirectArcS,id_eq,Complex.ofReal_one]
  ring

theorem right_direct_arc_bank_left {η : ℝ} (hη : η = 1 ∨ η = -1) (j : ℕ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/2)) : rightDirectArcBank (rightDirectArcK η j θ) = 1 := by
  unfold rightDirectArcBank
  rw [right_direct_arc_k_real hη]
  exact if_pos (mul_nonneg (good_radius_positive j).le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hθ.1],hθ.2⟩))

theorem right_direct_arc_bank_right {η : ℝ} (hη : η = 1 ∨ η = -1) (j : ℕ)
    {θ : ℝ} (hθ : θ ∈ Ioc (Real.pi/2) Real.pi) : rightDirectArcBank (rightDirectArcK η j θ) = -1 := by
  unfold rightDirectArcBank
  rw [right_direct_arc_k_real hη]
  exact if_neg (not_le.mpr (mul_neg_of_pos_of_neg (good_radius_positive j)
    (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [pi_pos,hθ.2]))))

end RWZ
