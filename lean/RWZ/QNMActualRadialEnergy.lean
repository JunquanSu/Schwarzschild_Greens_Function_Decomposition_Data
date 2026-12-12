import RWZ.QNMActualRadialSource

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- Primitive real-ODE estimate. The weight cancels the actual growing
free rate when Re(s)<=0, before taking a uniform bound. -/
theorem weighted_real_state {V : ℝ → ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {s : ℂ} (hs : s≠0) (hsR : 1≤‖s‖) (hre : s.re≤0) {u v : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v ((s^2+(V x:ℂ))*u x) x)
    (A X : ℝ) (hAX : A≤X) :
    ‖Complex.exp (s*(X:ℂ)) • (u X,v X/s)‖≤
      (sqrt 2*Real.exp (potentialMass V/2))*‖Complex.exp (s*(A:ℂ)) • (u A,v A/s)‖ := by
  let E := |s.re| *(X-A)+potentialMass V/(2*‖s‖)
  have he := horizon_lower_energy_growth hVc hVi hs hu hv A X hAX
  have hn := horizon_state_transport_norm_of_energy (u A,v A/s) (u X,v X/s) E (by
    convert he using 1
    dsimp [E]
    congr 2
    field_simp
    <;> ring)
  have hQ : 0≤potentialMass V := integral_nonneg (fun x => abs_nonneg _)
  have hphase : s.re*X+E=s.re*A+potentialMass V/(2*‖s‖) := by
    dsimp [E]
    rw [abs_of_nonpos hre]
    ring
  have hdiv : potentialMass V/(2*‖s‖)≤potentialMass V/2 := by
    apply (div_le_div_of_nonneg_left hQ (by norm_num : (0:ℝ)<2) _)
    linarith
  simp only [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ Real.exp (s.re*X)*(sqrt 2*‖(u A,v A/s)‖*Real.exp E) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = sqrt 2*(Real.exp (s.re*A)*‖(u A,v A/s)‖)*Real.exp (potentialMass V/(2*‖s‖)) := by
      have hp : Real.exp (s.re*X)*Real.exp E=Real.exp (s.re*A)*Real.exp (potentialMass V/(2*‖s‖)) := by
        rw [←Real.exp_add,←Real.exp_add,hphase]
      calc
        _ = sqrt 2*‖(u A,v A/s)‖*(Real.exp (s.re*X)*Real.exp E) := by ring
        _ = _ := by rw [hp]; ring
    _ ≤ sqrt 2*(Real.exp (s.re*A)*‖(u A,v A/s)‖)*Real.exp (potentialMass V/2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (by positivity)
    _ = _ := by ring

/-- The actual collar normalization gives an automatic uniform weighted
seed bound; no radial estimate is passed by a caller. -/
theorem actual_weighted_initial (ell : ℕ) (a R B : ℝ) (s : ℂ) (hs : s≠0)
    (hR : 0<R) (hre : s.re≤0) :
    ‖weightedState ell a R B s (1/R)‖≤‖ExteriorCollar.collarFamily .axial ell a R B 1 s‖ := by
  have hi : normalizedState ell a R B s (1/R)=
      ((ExteriorCollar.collarFamily .axial ell a R B 1 s).1,
       -(ExteriorCollar.collarFamily .axial ell a R B 1 s).2) := by
    simp only [normalizedState,actual_initial,seed]
    apply Prod.ext
    · rfl
    · dsimp only
      field_simp
      ring
  have he : ‖Complex.exp (s*(((1/R:ℝ):ℂ)))‖≤1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg hre (by positivity : 0≤1/R)
  rw [weightedState,norm_smul,hi]
  have hn : ‖((ExteriorCollar.collarFamily .axial ell a R B 1 s).1,
      -(ExteriorCollar.collarFamily .axial ell a R B 1 s).2)‖=
      ‖ExteriorCollar.collarFamily .axial ell a R B 1 s‖ := by simp [Prod.norm_def]
  rw [hn]
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (one_mul _)

/-- Actual two-row boundedness along every finite positive real segment
starting at 1/R, on the whole high fixed frequency disk. -/
theorem actual_weighted_uniform (ell : ℕ) (hell : 2≤ell)
    {a B : ℝ} (ha : 0<a) (hB : ExteriorCollar.farHeight<B) :
    ∃ M : ℝ,0<M ∧ ∀ R : ℝ,8*(a+1)≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ∀ X : ℝ,1/R≤X → ‖weightedState ell a R B s X‖≤M := by
  obtain ⟨K,hK,hb⟩ := ExteriorCollar.collar_family_uniform_bound .axial ell hell ha hB
  let M := (sqrt 2*Real.exp (potentialMass (physicalPotential .axial ell)/2))*K
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro R hR s hs X hX
  have hRp : 0<R := by linarith
  have hf := ExteriorCollar.collar_disk_frequency_control ha hR hs
  have hs0 := hf.2.1
  have hnR : 1≤‖s‖ := by
    have hh := critical_collar_frequency_lower (show 2*a≤R by linarith) hs
    linarith
  have hre : s.re≤0 := by
    have hh := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
    rw [Complex.add_re,Complex.ofReal_re] at hh
    linarith [abs_le.mp hh]
  have hu (x : ℝ) : HasDerivAt (fun y => (state ell a R B s y).1) (state ell a R B s x).2 x :=
    (actual_state_derivative ell hell a R B s x).fst
  have hv (x : ℝ) : HasDerivAt (fun y => (state ell a R B s y).2)
      ((s^2+(physicalPotential .axial ell x:ℂ))*(state ell a R B s x).1) x :=
    (actual_state_derivative ell hell a R B s x).snd
  have he := weighted_real_state (physical_potential_properties .axial ell hell).1
    (physical_potential_properties .axial ell hell).2.1 hs0 hnR hre hu hv (1/R) X hX
  have hi := (actual_weighted_initial ell a R B s hs0 hRp hre).trans
    (hb R 1 s hR (Or.inl rfl) (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs))
  exact he.trans (mul_le_mul_of_nonneg_left hi (by positivity))

end RWZ.QNMActualRadial
