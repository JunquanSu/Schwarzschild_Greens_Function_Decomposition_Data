import RWZ.ExteriorCriticalReturnRate

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology

/-- Exact free-plane coordinates of the ACTUAL real collar state.
These are finite-point coordinates, not yet asymptotic scattering data. -/
noncomputable def outgoingPlane (ell : ℕ) (a R B : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s*((1/R:ℝ):ℂ))*
    ((ExteriorCollar.collarFamily .axial ell a R B 1 s).1+
     (ExteriorCollar.collarFamily .axial ell a R B 1 s).2)/2
noncomputable def incomingPlane (ell : ℕ) (a R B : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s*((1/R:ℝ):ℂ))*
    ((ExteriorCollar.collarFamily .axial ell a R B 1 s).1-
     (ExteriorCollar.collarFamily .axial ell a R B 1 s).2)/2

theorem return_final_z {R : ℝ} (hR : 0 < R) (s : ℂ) :
    criticalCollarScaled s R (sqrt R)+returnK s*((Real.pi-1/sqrt R:ℝ):ℂ) =
      s*((1/R:ℝ):ℂ)-s*(Complex.I*(Real.pi:ℂ)) := by
  rw [return_gap_identity hR]
  unfold criticalCollarScaled returnK
  push_cast
  ring

/-- The actual returned coordinates have the exact critical phase restored.
No sheet selection is inferred from a Wronskian or exponential identity. -/
theorem return_coordinates_real (ell : ℕ) (a B : ℝ) {R : ℝ}
    (hR : 0 < R) (s : ℂ) :
    returnCoordinates ell a R B s (Real.pi-1/sqrt R) =
      (outgoingPlane ell a R B s,
       Complex.exp (2*s*(Complex.I*(Real.pi:ℂ)))*incomingPlane ell a R B s) := by
  let z := criticalCollarScaled s R (sqrt R)+returnK s*((Real.pi-1/sqrt R:ℝ):ℂ)
  let E := Complex.exp (s*(Complex.I*(Real.pi:ℂ)))
  have hplus : Complex.exp z*E = Complex.exp (s*((1/R:ℝ):ℂ)) := by
    rw [show E=Complex.exp (s*(Complex.I*(Real.pi:ℂ))) from rfl,←Complex.exp_add]
    congr 1
    rw [show z=s*((1/R:ℝ):ℂ)-s*(Complex.I*(Real.pi:ℂ)) from return_final_z hR s]
    ring
  have hminus : Complex.exp (-z)*E =
      Complex.exp (2*s*(Complex.I*(Real.pi:ℂ)))*Complex.exp (-s*((1/R:ℝ):ℂ)) := by
    rw [show E=Complex.exp (s*(Complex.I*(Real.pi:ℂ))) from rfl,←Complex.exp_add,←Complex.exp_add]
    congr 1
    rw [show z=s*((1/R:ℝ):ℂ)-s*(Complex.I*(Real.pi:ℂ)) from return_final_z hR s]
    ring
  change planeCoordinates z (E • returnState ell a R B s (1/sqrt R) (Real.pi-1/sqrt R)) = _
  rw [return_endpoint_dictionary]
  apply Prod.ext
  · change Complex.exp z*(E*(ExteriorCollar.collarFamily .axial ell a R B 1 s).1-
      E*(-(ExteriorCollar.collarFamily .axial ell a R B 1 s).2))/2 = _
    rw [show Complex.exp z*(E*(ExteriorCollar.collarFamily .axial ell a R B 1 s).1-
      E*(-(ExteriorCollar.collarFamily .axial ell a R B 1 s).2))/2 =
      (Complex.exp z*E)*((ExteriorCollar.collarFamily .axial ell a R B 1 s).1+
        (ExteriorCollar.collarFamily .axial ell a R B 1 s).2)/2 by ring,hplus]
    rfl
  · change Complex.exp (-z)*(E*(ExteriorCollar.collarFamily .axial ell a R B 1 s).1+
      E*(-(ExteriorCollar.collarFamily .axial ell a R B 1 s).2))/2 = _
    rw [show Complex.exp (-z)*(E*(ExteriorCollar.collarFamily .axial ell a R B 1 s).1+
      E*(-(ExteriorCollar.collarFamily .axial ell a R B 1 s).2))/2 =
      (Complex.exp (-z)*E)*((ExteriorCollar.collarFamily .axial ell a R B 1 s).1-
        (ExteriorCollar.collarFamily .axial ell a R B 1 s).2)/2 by ring,hminus]
    unfold incomingPlane
    ring

theorem return_plane_coefficients (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      ‖s+(R:ℂ)‖ ≤ a →
      ‖outgoingPlane ell a R B s-1‖ ≤ C/sqrt R ∧
      ‖Complex.exp (2*s*(Complex.I*(Real.pi:ℂ)))*incomingPlane ell a R B s-2*Complex.I‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := return_actual_coordinates ell hell ha hB
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs
  have he := hb R hR s hs
  rwa [return_coordinates_real ell a B (hR0.trans_le hR) s] at he

theorem return_plane_analytic (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hB : ExteriorCollar.farHeight < B) :
    AnalyticOnNhd ℂ (outgoingPlane ell a R B) (closedBall (-(R:ℂ)) a) ∧
    AnalyticOnNhd ℂ (incomingPlane ell a R B) (closedBall (-(R:ℂ)) a) := by
  have hf := ExteriorCollar.collar_family_analytic .axial ell hell ha hR hB (Or.inl rfl)
  constructor
  · intro s hs
    have he : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*((1/R:ℝ):ℂ))) s := by fun_prop
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
      (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hf s hs)
    have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
      (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hf s hs)
    exact (he.mul (h1.add h2)).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
  · intro s hs
    have he : AnalyticAt ℂ (fun s : ℂ => Complex.exp (-s*((1/R:ℝ):ℂ))) s := by fun_prop
    have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
      (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hf s hs)
    have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
      (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hf s hs)
    exact (he.mul (h1.sub h2)).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)

/-- Actual specified-bank ray Jost and its actual derivative, at the real
collar. The second row keeps its original minus-s normalization here. -/
theorem return_plane_physical_bank (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} {s : ℂ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hB : ExteriorCollar.farHeight < B) (hs : ‖s+(R:ℂ)‖ ≤ a)
    (hd : 0 ≤ (ExteriorJost.damping s 1).re) :
    outgoingPlane ell a R B s = Complex.exp (s*((1/R:ℝ):ℂ))*
      (ExteriorJost.outgoingJost .axial ell (1/R) 1 s 0+
       ExteriorJost.outgoingPrime .axial ell (1/R) 1 s 0/(-s))/2 ∧
    incomingPlane ell a R B s = Complex.exp (-s*((1/R:ℝ):ℂ))*
      (ExteriorJost.outgoingJost .axial ell (1/R) 1 s 0-
       ExteriorJost.outgoingPrime .axial ell (1/R) 1 s 0/(-s))/2 := by
  have hb := ExteriorCollar.collar_family_physical_bank .axial ell hell ha hR hB
    (Or.inl rfl) (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs) hd
  simp [outgoingPlane,incomingPlane,hb]

theorem return_incoming_phase_bound {a R : ℝ} {s : ℂ} (hs : ‖s+(R:ℂ)‖ ≤ a) :
    ‖Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ))))‖ ≤ Real.exp (2*Real.pi*a) := by
  have him : |s.im| ≤ a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  rw [Complex.norm_exp]
  have hi : (-(2*s*(Complex.I*(Real.pi:ℂ)))).re = 2*Real.pi*s.im := by
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [hi]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp him).2 (by positivity))

/-- Literal incoming phase, restored rather than discarded into O(1).
The same entire fixed-width disk is retained, including every real lattice. -/
theorem return_actual_plane_rates (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      ‖s+(R:ℂ)‖ ≤ a →
      ‖outgoingPlane ell a R B s-1‖ ≤ C/sqrt R ∧
      ‖incomingPlane ell a R B s-2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ))))‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := return_plane_coefficients ell hell ha hB
  let D := Real.exp (2*Real.pi*a)
  refine ⟨R0,max C (D*C),hR0,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro R hR s hs
  have he := hb R hR s hs
  let θ := 2*s*(Complex.I*(Real.pi:ℂ))
  have hθ : Complex.exp (-θ)*Complex.exp θ=1 := by
    rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  have hid : incomingPlane ell a R B s-2*Complex.I*Complex.exp (-θ) =
      Complex.exp (-θ)*(Complex.exp θ*incomingPlane ell a R B s-2*Complex.I) := by
    rw [mul_sub,←mul_assoc,hθ,one_mul]
    ring
  constructor
  · exact he.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg R))
  · rw [hid,norm_mul]
    apply (mul_le_mul (return_incoming_phase_bound hs) he.2 (norm_nonneg _) (Real.exp_pos _).le).trans
    calc
      _ = D*C/sqrt R := by dsimp [D]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (sqrt_nonneg R)

end RWZ.ExteriorCriticalReturn
