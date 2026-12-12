import RWZ.QNMActualRadialDecay

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- AR1: actual analytic continuation to each fixed positive real observer.
All radial, derivative and incoming estimates are derived internally from
actual return plus the actual finite physical propagation and potential. -/
theorem actual_radial_ready (ell : ℕ) (hell : 2≤ell)
    {a B X : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight (Real.pi+2)<B) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R →
      AnalyticOnNhd ℂ (fun s => weightedState ell a R B s X) (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ,‖s+(R:ℂ)‖≤a → ‖weightedState ell a R B s X-(1,-1)‖≤C/sqrt R := by
  have hfar : ExteriorCollar.farHeight<B := lt_of_le_of_lt (le_max_left _ _) hB
  obtain ⟨Rc,Cc,hRc,hCc,hcoeff⟩ := ExteriorCriticalReturn.actual_right_return_ready ell hell ha hB
  obtain ⟨M,hM,hfree⟩ := actual_free_error ell hell ha hfar
  let Q := potentialMass (physicalPotential .axial ell)
  let E := Cc+2*Real.exp (2*Real.pi*a)
  let C := 2*M*Q+Cc+E/X
  have hQ : 0≤Q := integral_nonneg (fun t => abs_nonneg _)
  have hE : 0<E := by dsimp [E]; positivity
  refine ⟨max Rc (max (8*(a+1)) (1/X)),C,
    lt_of_lt_of_le hRc (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR
  have hRg : 8*(a+1)≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRX : 1/X≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := by linarith
  have hRp : 0<R := by linarith
  have hAX : 1/R≤X := (div_le_iff₀ hRp).mpr (by
    have hh := (div_le_iff₀ hX).mp hRX
    nlinarith)
  refine ⟨actual_weighted_analytic ell hell ha hRg hfar X,?_⟩
  intro s hs
  have hc := (hcoeff R ((le_max_left _ _).trans hR)).2.2 s hs
  have hf := hfree R hRg s hs X hAX
  have hmodel := free_model_error ell hCc.le hR1 hX (by linarith) hs hc.1 hc.2
  have hsn := critical_collar_frequency_lower (show 2*a≤R by linarith) hs
  have hprop : M*Q/‖s‖≤(2*M*Q)/sqrt R := by
    calc
      _ ≤ M*Q/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hsn
      _ = (2*M*Q)*(1/R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (inverse_radius_sqrt hR1) (by positivity : 0≤2*M*Q)).trans_eq (by ring)
  calc
    _ ≤ ‖weightedState ell a R B s X-freeModel ell a R B s X‖+
      ‖freeModel ell a R B s X-(1,-1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*M*Q)/sqrt R+(Cc+E/X)/sqrt R := add_le_add (hf.trans hprop) hmodel
    _ = C/sqrt R := by dsimp [C]; ring

/-- Same quantitative theorem for the ACTUAL plus-bank ContinuedUP state,
with its physical closed damping guard kept explicit. -/
theorem actual_plus_bank_rows (ell : ℕ) (hell : 2≤ell)
    {a B X : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight (Real.pi+2)<B) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      0≤(ExteriorJost.damping s 1).re →
      ‖Complex.exp (s*(X:ℂ))*ContinuedUP.value .axial ell 1 s X-1‖≤C/sqrt R ∧
      ‖Complex.exp (s*(X:ℂ))*(ContinuedUP.first .axial ell 1 s X/s)+1‖≤C/sqrt R := by
  obtain ⟨Rt,C,hRt,hC,hb⟩ := actual_radial_ready ell hell ha hB hX
  refine ⟨max Rt (8*(a+1)),C,lt_of_lt_of_le hRt (le_max_left _ _),hC,?_⟩
  intro R hR s hs hd
  have hRg := (le_max_right _ _).trans hR
  have he := (hb R ((le_max_left _ _).trans hR)).2 s hs
  rw [actual_weighted_physical_plus_bank ell hell ha hRg
    (lt_of_le_of_lt (le_max_left _ _) hB) hs hd X] at he
  have h1 := (norm_fst_le (Complex.exp (s*(X:ℂ)) •
    (ContinuedUP.value .axial ell 1 s X,ContinuedUP.first .axial ell 1 s X/s)-(1,-1))).trans he
  have h2 := (norm_snd_le (Complex.exp (s*(X:ℂ)) •
    (ContinuedUP.value .axial ell 1 s X,ContinuedUP.first .axial ell 1 s X/s)-(1,-1))).trans he
  simpa only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,sub_neg_eq_add] using And.intro h1 h2

end RWZ.QNMActualRadial
