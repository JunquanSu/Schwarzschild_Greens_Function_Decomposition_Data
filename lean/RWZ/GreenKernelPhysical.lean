import RWZ.GreenKernelWholeLine

/-! The actual unit-normalized IN and reflected UP solutions.
The nonzero Wronskian is proved from the ODE and endpoint construction.
-/
namespace RWZ.GreenKernel
open Set Filter MeasureTheory
open scoped Topology

noncomputable def classicalOfState {A : ℝ → ℂ} (hA : Continuous A)
    (f : ℝ → ℂ) (hfd : ∀ x, HasDerivAt f (deriv f x) x)
    (hfdd : ∀ x, HasDerivAt (deriv f) (A x*f x) x) : ClassicalSolution A where
  value := f
  regularity := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr
      (fun x => (hfd x).continuousAt)
    apply (contDiff_succ_iff_deriv (n:=1)).mpr
    refine ⟨fun x => (hfd x).differentiableAt, ?_, ?_⟩
    · intro he
      norm_num at he
    · apply contDiff_one_iff_deriv.mpr
      refine ⟨fun x => (hfdd x).differentiableAt, ?_⟩
      have he : deriv (deriv f) = fun x => A x*f x :=
        funext (fun x => (hfdd x).deriv)
      rw [he]
      exact hA.mul hc
  equation := fun x => (hfdd x).deriv

noncomputable def reflectedPotential (V : ℝ → ℝ) (x : ℝ) : ℝ := V (-x)

theorem reflectedPotential_integrable {V : ℝ → ℝ} (hV : Integrable V) :
    Integrable (reflectedPotential V) :=
  (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp hV.aestronglyMeasurable |>.2 hV

theorem reflectedPotential_mass (V : ℝ → ℝ) :
    potentialMass (reflectedPotential V) = potentialMass V := by
  unfold potentialMass reflectedPotential
  exact integral_neg_eq_self (fun x => |V x|) volume

noncomputable def inSolution {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    ClassicalSolution (fun x => z^2+(V x:ℂ)) :=
  classicalOfState (by fun_prop) (complexHorizonIN V z)
    (fun x => by
      have hz0 : z ≠ 0 := by intro he; simp [he] at hz
      have hd := complex_horizon_in_derivative hz.le hz0 hV hs hVc x
      rw [← hd.deriv] at hd
      exact hd)
    (complex_horizon_in_second_derivative hz.le
      (by intro he; simp [he] at hz) hV hs hVc)

noncomputable def reflectedSolution {A : ℝ → ℂ} (H : ClassicalSolution A) :
    ClassicalSolution (fun x => A (-x)) where
  value := fun x => H.value (-x)
  regularity := H.regularity.comp contDiff_neg
  equation := by
    intro x
    have hd (x : ℝ) : HasDerivAt (fun t => H.value (-t)) (-deriv H.value (-x)) x := by
      convert (H.hasDeriv_value (-x)).scomp x (hasDerivAt_id x).neg using 1
      simp
    have he : deriv (fun t => H.value (-t)) = fun t => -deriv H.value (-t) :=
      funext (fun t => (hd t).deriv)
    rw [he]
    have hdd := ((H.hasDeriv_first (-x)).scomp x (hasDerivAt_id x).neg).neg
    convert hdd.deriv using 1
    simp

noncomputable def upSolution {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    ClassicalSolution (fun x => z^2+(V x:ℂ)) where
  value := fun x => complexHorizonIN (reflectedPotential V) z (-x)
  regularity := (inSolution hz (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (by simpa [reflectedPotential_mass] using hs)).regularity.comp
      contDiff_neg
  equation := by
    intro x
    have he := (reflectedSolution (inSolution hz (reflectedPotential_integrable hV)
      (hVc.comp continuous_neg) (by simpa [reflectedPotential_mass] using hs))).equation x
    simpa only [reflectedPotential, neg_neg] using he

theorem inSolution_decay {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    Tendsto (inSolution hz hV hVc hs).value atBot (𝓝 0) ∧
    Tendsto (deriv (inSolution hz hV hVc hs).value) atBot (𝓝 0) := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  constructor
  · exact complex_horizon_normalized_decay hz one_ne_zero
      (by simpa using complex_horizon_in_unit_boundary hz.le hz0 hV hs)
  · exact complex_horizon_normalized_decay hz hz0
      (complex_horizon_in_derivative_unit_boundary hz.le hz0 hV hs hVc)

theorem inSolution_nontrivial {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    ∃ x, (inSolution hz hV hVc hs).value x ≠ 0 := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  obtain ⟨x,hx⟩ := ((complex_horizon_in_unit_boundary hz.le hz0 hV hs).eventually_ne
    one_ne_zero).exists
  refine ⟨x, fun he => ?_⟩
  change complexHorizonIN V z x = 0 at he
  simp only [he, zero_div] at hx
  exact hx rfl

theorem upSolution_decay {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    Tendsto (upSolution hz hV hVc hs).value atTop (𝓝 0) ∧
    Tendsto (deriv (upSolution hz hV hVc hs).value) atTop (𝓝 0) := by
  let R := inSolution hz (reflectedPotential_integrable hV) (hVc.comp continuous_neg)
    (by simpa [reflectedPotential_mass] using hs)
  have hr := inSolution_decay hz (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (by simpa [reflectedPotential_mass] using hs)
  have hd (x : ℝ) : HasDerivAt (upSolution hz hV hVc hs).value
      (-deriv R.value (-x)) x := by
    convert (R.hasDeriv_value (-x)).scomp x (hasDerivAt_id x).neg using 1
    simp
  constructor
  · exact hr.1.comp tendsto_neg_atTop_atBot
  · have ht := (hr.2.comp tendsto_neg_atTop_atBot).neg
    simp only [neg_zero] at ht
    exact ht.congr' (Eventually.of_forall (fun x => (hd x).deriv.symm))

theorem upSolution_nontrivial {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    ∃ x, (upSolution hz hV hVc hs).value x ≠ 0 := by
  obtain ⟨x,hx⟩ := inSolution_nontrivial hz (reflectedPotential_integrable hV)
    (hVc.comp continuous_neg) (by simpa [reflectedPotential_mass] using hs)
  refine ⟨-x, ?_⟩
  change complexHorizonIN (reflectedPotential V) z (- -x) ≠ 0
  simpa only [neg_neg] using hx

/-- The physical IN/UP pair has nonzero W: no W premise, kernel bound,
or Born identification is assumed. -/
theorem in_up_denominator_ne_zero {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    denominator (inSolution hz hV hVc hs) (upSolution hz hV hVc hs) ≠ 0 :=
  denominator_ne_zero_of_decay hz hV hVc
    (by nlinarith [norm_nonneg z]) _ _
    (inSolution_nontrivial hz hV hVc hs) (upSolution_nontrivial hz hV hVc hs)
    (inSolution_decay hz hV hVc hs).1 (inSolution_decay hz hV hVc hs).2
    (upSolution_decay hz hV hVc hs).1 (upSolution_decay hz hV hVc hs).2

theorem upSolution_unit_boundary {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    Tendsto (fun x => (upSolution hz hV hVc hs).value x /
      Complex.exp (-z*(x:ℂ))) atTop (𝓝 1) := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have ht := (complex_horizon_in_unit_boundary hz.le hz0
    (reflectedPotential_integrable hV) (by simpa [reflectedPotential_mass] using hs)).comp
      tendsto_neg_atTop_atBot
  apply ht.congr'
  filter_upwards [] with x
  change complexHorizonIN (reflectedPotential V) z (-x)/Complex.exp (z*((-x:ℝ):ℂ)) =
    complexHorizonIN (reflectedPotential V) z (-x)/Complex.exp (-z*(x:ℂ))
  congr 2
  push_cast
  ring

theorem upSolution_derivative_unit_boundary {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) :
    Tendsto (fun x => deriv (upSolution hz hV hVc hs).value x /
      (-z*Complex.exp (-z*(x:ℂ)))) atTop (𝓝 1) := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  let R := inSolution hz (reflectedPotential_integrable hV) (hVc.comp continuous_neg)
    (by simpa [reflectedPotential_mass] using hs)
  have hd (x : ℝ) : HasDerivAt (upSolution hz hV hVc hs).value
      (-deriv R.value (-x)) x := by
    convert (R.hasDeriv_value (-x)).scomp x (hasDerivAt_id x).neg using 1
    simp
  have ht := (complex_horizon_in_derivative_unit_boundary hz.le hz0
    (reflectedPotential_integrable hV) (by simpa [reflectedPotential_mass] using hs)
    (hVc.comp continuous_neg)).comp tendsto_neg_atTop_atBot
  apply ht.congr'
  filter_upwards [] with x
  change deriv R.value (-x)/(z*Complex.exp (z*((-x:ℝ):ℂ))) = _
  rw [(hd x).deriv]
  have he : z*((-x:ℝ):ℂ) = -z*(x:ℂ) := by push_cast; ring
  rw [he]
  ring

theorem physical_in_up_denominator_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {z : ℂ} (hz : 0 < z.re) (hs : potentialMass (physicalPotential p ell) < ‖z‖) :
    denominator
      (inSolution hz (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 hs)
      (upSolution hz (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1 hs) ≠ 0 :=
  in_up_denominator_ne_zero hz _ _ hs

end RWZ.GreenKernel

#print axioms RWZ.GreenKernel.in_up_denominator_ne_zero
#print axioms RWZ.GreenKernel.physical_in_up_denominator_ne_zero
