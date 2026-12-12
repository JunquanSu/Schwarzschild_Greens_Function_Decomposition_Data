import RWZ.GeneralASWalkEvaluationKernelPolar
import RWZ.GeneralASWalkEvaluationKernelSource

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem wae_polar_W_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun s => ContinuedUP.fullW .polar ell hell σ s)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (ghcActualW ell:ℂ)) := by
  apply (wae_rw_W_limit ell hell hσ).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (wae_W_parity ell hell hσ hs).symm

noncomputable def waeZResidue (ell : ℕ) (X Y : ℝ) : ℂ :=
  ((ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*(specialXi (multipoleL ell) (min X Y):ℂ)))*
    waeZUp ell (max X Y)/(ghcActualW ell:ℂ)

theorem wae_polar_residue_nonzero (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) : waeZResidue ell X Y≠0 := by
  have hL := multipole_L_bound ell hell
  dsimp [waeZResidue,waeZUp]
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell))
  apply mul_ne_zero
  · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (ghc_actual_ch_negative ell hell).ne)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
        (Complex.ofReal_ne_zero.mpr (special_xi_positive hL _).ne'))
  · exact div_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
      (Complex.ofReal_ne_zero.mpr (special_xi_positive hL _).ne')

/-- Actual WHOLE polar Green has a common nonzero leading Laurent
coefficient at the lower AS point, for every integer ell>=2 and all X,Y. -/
theorem wae_polar_green_residue (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => (s-waeAS ell)*ContinuedUP.green .polar ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (waeZResidue ell X Y)) := by
  have hi := wae_polar_incoming_residue ell hell hσ (min X Y)
  have hu := wae_polar_up_limit ell hell hσ (max X Y)
  have ht := (hi.mul hu).div (wae_polar_W_limit ell hell hσ)
    (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell))
  convert ht using 1
  funext s
  rw [ContinuedUP.green_quotient]
  dsimp only [Pi.div_apply]
  ring

theorem wae_polar_both_banks (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    Tendsto (fun s => (s-waeAS ell)*ContinuedUP.green .polar ell hell 1 s X Y)
      (𝓝[rayDampingDomain 1] (waeAS ell)) (𝓝 (waeZResidue ell X Y)) ∧
    Tendsto (fun s => (s-waeAS ell)*ContinuedUP.green .polar ell hell (-1) s X Y)
      (𝓝[rayDampingDomain (-1)] (waeAS ell)) (𝓝 (waeZResidue ell X Y)) ∧
    waeZResidue ell X Y≠0 :=
  ⟨wae_polar_green_residue ell hell (Or.inl rfl) X Y,
    wae_polar_green_residue ell hell (Or.inr rfl) X Y,wae_polar_residue_nonzero ell hell X Y⟩

theorem wae_polar_no_finite_limit (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    ¬∃ c : ℂ, Tendsto (fun s => ContinuedUP.green .polar ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 c) := by
  letI : NeBot (𝓝[rayDampingDomain σ] (waeAS ell)) :=
    strict_boundary_filter_neBot hσ (by rw [wae_as_damping ell hell hσ])
  rintro ⟨c,hc⟩
  have hi : Tendsto (fun s : ℂ => s-waeAS ell) (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const (waeAS ell) :
      Tendsto (fun s : ℂ => s-waeAS ell) (𝓝[rayDampingDomain σ] (waeAS ell)) (𝓝 (waeAS ell-waeAS ell)))
  have hz := hi.mul hc
  simp only [zero_mul] at hz
  exact wae_polar_residue_nonzero ell hell X Y
    (tendsto_nhds_unique (wae_polar_green_residue ell hell hσ X Y) hz)

theorem wae_residue_scalar (c p b w x y : ℂ) (hb : b≠0) :
    c/(p*x)*(b/y)/w=c/(p*b*w)*(b/x)*(b/y) := by
  calc
    _ = (b*b⁻¹)*(c/(p*x)*(b/y)/w) := by rw [mul_inv_cancel₀ hb,one_mul]
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem wae_polar_residue_separated (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    waeZResidue ell X Y=
      (ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*((multipoleL ell-2:ℝ):ℂ)*(ghcActualW ell:ℂ))*
        waeZUp ell X*waeZUp ell Y := by
  have hb : ((multipoleL ell-2:ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by have := multipole_L_bound ell hell; linarith)
  rcases le_total X Y with h|h
  · simp only [waeZResidue,min_eq_left h,max_eq_right h,waeZUp]
    exact wae_residue_scalar _ _ _ _ _ _ hb
  · simp only [waeZResidue,min_eq_right h,max_eq_left h,waeZUp]
    exact (wae_residue_scalar _ _ _ _ _ _ hb).trans (by ring)

theorem wae_polar_residue_derivative (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    HasDerivAt (fun Z => waeZResidue ell Z Y)
      (physicalDarbouxU (multipoleL ell) X*waeZResidue ell X Y) X := by
  have he : (fun Z => waeZResidue ell Z Y)=fun Z =>
      (ghcActualCH ell:ℂ)/(((multipoleL ell+1:ℝ):ℂ)*((multipoleL ell-2:ℝ):ℂ)*(ghcActualW ell:ℂ))*
        waeZUp ell Z*waeZUp ell Y := funext (fun Z => wae_polar_residue_separated ell hell Z Y)
  rw [he]
  convert ((wae_zup_derivative ell hell X).const_mul _).mul_const (waeZUp ell Y) using 1
  rw [wae_polar_residue_separated ell hell X Y]
  ring

theorem wae_polar_residue_source_jump (ell : ℕ) (hell : 2≤ell) (Y : ℝ) :
    derivWithin (fun X => waeZResidue ell X Y) (Ici Y) Y-
      derivWithin (fun X => waeZResidue ell X Y) (Iic Y) Y=0 := by
  have hd := wae_polar_residue_derivative ell hell Y Y
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici Y Y left_mem_Ici),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic Y Y right_mem_Iic)]
  ring

theorem wae_polar_eventual_source (ell : ℕ) (hell : 2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (Y : ℝ) :
    ∀ᶠ s in 𝓝[rayDampingDomain σ] (waeAS ell),
      derivWithin (fun X => ContinuedUP.green .polar ell hell σ s X Y) (Ici Y) Y-
        derivWithin (fun X => ContinuedUP.green .polar ell hell σ s X Y) (Iic Y) Y=1 := by
  filter_upwards [(wae_polar_W_limit ell hell hσ).eventually_ne
    (Complex.ofReal_ne_zero.mpr (wae_actual_w_nonzero ell hell))] with s hs
  exact ContinuedUP.green_source_jump .polar ell hell σ s hs Y

end RWZ
