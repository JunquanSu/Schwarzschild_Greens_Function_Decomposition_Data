import RWZ.ExteriorCriticalReturnCoordinates

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology

noncomputable def returnCoordinates (ell : ℕ) (a R B : ℝ) (s : ℂ) (t : ℝ) : RadialState :=
  planeCoordinates (criticalCollarScaled s R (sqrt R)+returnK s*(t:ℂ))
    (criticalState ell a R B s (1/sqrt R) t)

theorem return_coordinates_zero (ell : ℕ) (a R B : ℝ) (s : ℂ) :
    returnCoordinates ell a R B s 0 = planeCoordinates (criticalCollarScaled s R (sqrt R))
      (criticalState ell a R B s (1/sqrt R) 0) := by
  simp only [returnCoordinates,Complex.ofReal_zero,mul_zero,add_zero]

theorem return_height_weaken {B : ℝ}
    (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    max ExteriorCollar.farHeight Real.pi < B := by
  apply max_lt
  · exact lt_of_le_of_lt (le_max_left _ _) hB
  · have ht := le_max_right ExteriorCollar.farHeight (Real.pi+2)
    linarith

theorem return_critical_mode_errors (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      8*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      let δ := 1/sqrt R
      let T := Real.pi-δ
      let q := fun t => (criticalState ell a R B s δ t).1
      let p := fun t => (criticalState ell a R B s δ t).2
      ‖plusMode (returnK s) q p T-(q 0+p 0)‖ ≤ C/sqrt R ∧
      ‖minusMode (returnK s) q p T-(q 0-p 0)‖ ≤ C/sqrt R := by
  obtain ⟨C,hC,hb⟩ := return_actual_mode_errors ell hell ha (return_height_weaken hB)
  refine ⟨Real.exp (Real.pi*a)*C,by positivity,?_⟩
  intro R s hR hs
  let δ := 1/sqrt R
  let T := Real.pi-δ
  let q := fun t => (criticalState ell a R B s δ t).1
  let p := fun t => (criticalState ell a R B s δ t).2
  let qr := fun t => (returnState ell a R B s δ t).1
  let pr := fun t => (returnState ell a R B s δ t).2
  let E := Complex.exp (s*(Complex.I*(Real.pi:ℂ)))
  have he := hb R s hR hs
  have hp : plusMode (returnK s) q p T-(q 0+p 0) =
      E*(plusMode (returnK s) qr pr T-(qr 0+pr 0)) := by
    dsimp only [q,p,qr,pr,plusMode,criticalState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,E]
    ring
  have hm : minusMode (returnK s) q p T-(q 0-p 0) =
      E*(minusMode (returnK s) qr pr T-(qr 0-pr 0)) := by
    dsimp only [q,p,qr,pr,minusMode,criticalState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,E]
    ring
  change ‖plusMode (returnK s) q p T-(q 0+p 0)‖ ≤ _ ∧
    ‖minusMode (returnK s) q p T-(q 0-p 0)‖ ≤ _
  constructor
  · rw [hp,norm_mul]
    exact (mul_le_mul (return_critical_phase_bound hs) he.1 (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  · rw [hm,norm_mul]
    exact (mul_le_mul (return_critical_phase_bound hs) he.2 (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem return_coordinates_variation (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      max (8*(a+1)) (besselAffineFrameDiskCutoff a) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖(returnCoordinates ell a R B s (Real.pi-1/sqrt R)).1-
        (returnCoordinates ell a R B s 0).1‖ ≤ C/sqrt R ∧
      ‖(returnCoordinates ell a R B s (Real.pi-1/sqrt R)).2-
        (returnCoordinates ell a R B s 0).2‖ ≤ C/sqrt R := by
  obtain ⟨C,hC,hb⟩ := return_critical_mode_errors ell hell ha hB
  refine ⟨Real.exp 2*C/2,by positivity,?_⟩
  intro R s hR hs
  have he := hb R s ((le_max_left _ _).trans hR) hs
  have hg := return_initial_exponent_bound ha.le ((le_max_right _ _).trans hR) hs
  let q := fun t => (criticalState ell a R B s (1/sqrt R) t).1
  let p := fun t => (criticalState ell a R B s (1/sqrt R) t).2
  let T := Real.pi-1/sqrt R
  have hd := plane_coordinates_variation (criticalCollarScaled s R (sqrt R)) (returnK s) q p T
  have hd' : returnCoordinates ell a R B s T-returnCoordinates ell a R B s 0 =
      (Complex.exp (criticalCollarScaled s R (sqrt R))*(minusMode (returnK s) q p T-(q 0-p 0))/2,
       Complex.exp (-criticalCollarScaled s R (sqrt R))*(plusMode (returnK s) q p T-(q 0+p 0))/2) := by
    simpa only [returnCoordinates,q,p,Prod.mk.eta,Complex.ofReal_zero,mul_zero,add_zero] using hd
  have hf := congrArg Prod.fst hd'
  have hi := congrArg Prod.snd hd'
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] at hf hi
  constructor
  · rw [hf,norm_div,norm_mul,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (mul_le_mul hg.1 he.2 (norm_nonneg _) (Real.exp_pos _).le)
      (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · rw [hi,norm_div,norm_mul,Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (mul_le_mul hg.2 he.1 (norm_nonneg _) (Real.exp_pos _).le)
      (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- Both ACTUAL return coefficients have the uniform rate on the complete
fixed-width frequency disk. The initial estimate is consumed from MAIN's
actual selected terminal theorem; it is not a caller matching assumption. -/
theorem return_actual_coordinates (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      ‖s+(R:ℂ)‖ ≤ a →
      ‖(returnCoordinates ell a R B s (Real.pi-1/sqrt R)).1-1‖ ≤ C/sqrt R ∧
      ‖(returnCoordinates ell a R B s (Real.pi-1/sqrt R)).2-2*Complex.I‖ ≤ C/sqrt R := by
  obtain ⟨Rs,Cs,hRs,hCs,hseed⟩ := return_initial_coordinates_error ell hell ha hB
  obtain ⟨Cv,hCv,hvar⟩ := return_coordinates_variation ell hell ha hB
  refine ⟨max Rs (max (8*(a+1)) (besselAffineFrameDiskCutoff a)),Cs+Cv,
    lt_of_lt_of_le hRs (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hs0 := hseed R ((le_max_left _ _).trans hR) s hs
  have hv := hvar R s ((le_max_right _ _).trans hR) hs
  rw [←return_coordinates_zero ell a R B s] at hs0
  constructor
  · rw [show (returnCoordinates ell a R B s (Real.pi-1/sqrt R)).1-1 =
      ((returnCoordinates ell a R B s (Real.pi-1/sqrt R)).1-(returnCoordinates ell a R B s 0).1)+
      ((returnCoordinates ell a R B s 0).1-1) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hv.1 hs0.1).trans_eq (by ring))
  · rw [show (returnCoordinates ell a R B s (Real.pi-1/sqrt R)).2-2*Complex.I =
      ((returnCoordinates ell a R B s (Real.pi-1/sqrt R)).2-(returnCoordinates ell a R B s 0).2)+
      ((returnCoordinates ell a R B s 0).2-2*Complex.I) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hv.2 hs0.2).trans_eq (by ring))

end RWZ.ExteriorCriticalReturn
