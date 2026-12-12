import RWZ.GreenKernelVolterraEnergy

/-! Classical wrappers of the SAME actual complexHorizonIN values.
These wrappers remove only the proof-domain cutoff; no replacement
physical solution, series, density or flux is defined.
-/
namespace RWZ.GreenKernel.Volt
open Set Filter MeasureTheory
open scoped Topology

noncomputable def inClassical {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    ClassicalSolution (fun X => s^2+(V X:ℂ)) :=
  classicalOfState (by fun_prop) (complexHorizonIN V s)
    (fun X => by
      have hd := in_derivative hs hs0 hV hVc X
      rw [←hd.deriv] at hd
      exact hd)
    (in_second_derivative hs hs0 hV hVc)

noncomputable def upClassical {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    ClassicalSolution (fun X => s^2+(V X:ℂ)) where
  value := fun X => complexHorizonIN (reflectedPotential V) s (-X)
  regularity := (inClassical hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg)).regularity.comp contDiff_neg
  equation := by
    intro X
    have he := (reflectedSolution (inClassical hs hs0 (reflectedPotential_integrable hV)
      (hVc.comp continuous_neg))).equation X
    simpa only [reflectedPotential,neg_neg] using he

theorem inClassical_nontrivial {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    ∃ X, (inClassical hs hs0 hV hVc).value X ≠ 0 := by
  obtain ⟨X,hX⟩ := ((in_unit_boundary hs hs0 hV hVc).eventually_ne one_ne_zero).exists
  refine ⟨X,fun he => ?_⟩
  change complexHorizonIN V s X = 0 at he
  simp only [he,zero_div] at hX
  exact hX rfl

theorem upClassical_nontrivial {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 ≤ s.re) (hs0 : s ≠ 0) (hV : Integrable V) (hVc : Continuous V) :
    ∃ X, (upClassical hs hs0 hV hVc).value X ≠ 0 := by
  obtain ⟨X,hX⟩ := inClassical_nontrivial hs hs0 (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg)
  refine ⟨-X,?_⟩
  change complexHorizonIN (reflectedPotential V) s (- -X) ≠ 0
  simpa only [neg_neg] using hX

theorem inClassical_decay {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (inClassical hs.le (by intro he; simp [he] at hs) hV hVc).value atBot (𝓝 0) ∧
    Tendsto (deriv (inClassical hs.le (by intro he; simp [he] at hs) hV hVc).value)
      atBot (𝓝 0) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  constructor
  · exact complex_horizon_normalized_decay hs one_ne_zero
      (by simpa using in_unit_boundary hs.le hs0 hV hVc)
  · exact complex_horizon_normalized_decay hs hs0
      (in_derivative_unit_boundary hs.le hs0 hV hVc)

theorem upClassical_decay {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hV : Integrable V) (hVc : Continuous V) :
    Tendsto (upClassical hs.le (by intro he; simp [he] at hs) hV hVc).value atTop (𝓝 0) ∧
    Tendsto (deriv (upClassical hs.le (by intro he; simp [he] at hs) hV hVc).value)
      atTop (𝓝 0) := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  let R := inClassical hs.le hs0 (reflectedPotential_integrable hV) (hVc.comp continuous_neg)
  have hr := inClassical_decay hs (reflectedPotential_integrable hV) (hVc.comp continuous_neg)
  have hd (X : ℝ) : HasDerivAt (upClassical hs.le hs0 hV hVc).value
      (-deriv R.value (-X)) X := by
    convert (R.hasDeriv_value (-X)).scomp X (hasDerivAt_id X).neg using 1
    simp
  constructor
  · exact hr.1.comp tendsto_neg_atTop_atBot
  · have ht := (hr.2.comp tendsto_neg_atTop_atBot).neg
    simp only [neg_zero] at ht
    exact ht.congr' (Eventually.of_forall (fun X => (hd X).deriv.symm))

theorem positive_constructed_W_nonzero {V : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hV : Integrable V) (hVc : Continuous V) (hpos : ∀ X, 0 ≤ V X) :
    denominator
      (inClassical hs.le (by intro he; simp [he] at hs) hV hVc)
      (upClassical hs.le (by intro he; simp [he] at hs) hV hVc) ≠ 0 :=
  positive_denominator_ne_zero hs hVc hpos _ _
    (inClassical_nontrivial hs.le (by intro he; simp [he] at hs) hV hVc)
    (upClassical_nontrivial hs.le (by intro he; simp [he] at hs) hV hVc)
    (inClassical_decay hs hV hVc).1 (inClassical_decay hs hV hVc).2
    (upClassical_decay hs hV hVc).1 (upClassical_decay hs hV hVc).2

theorem physical_all_UHP_W_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 < s.re) :
    denominator
      (inClassical hs.le (by intro he; simp [he] at hs)
        (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1)
      (upClassical hs.le (by intro he; simp [he] at hs)
        (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1) ≠ 0 :=
  positive_constructed_W_nonzero hs _ _
    (fun X => ((physical_potential_properties p ell hell).2.2 X).le)

end RWZ.GreenKernel.Volt

#print axioms RWZ.GreenKernel.Volt.positive_constructed_W_nonzero
#print axioms RWZ.GreenKernel.Volt.physical_all_UHP_W_nonzero
