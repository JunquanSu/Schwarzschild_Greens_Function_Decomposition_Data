import RWZ.ContinuedUPKernel
import RWZ.GreenKernelVolterraControls

/-! Whole-line action for compact continuous sources. The only generic input
beyond the two classical solutions is W != 0; actual wrappers derive it.
No integrability or inverse assertion is assumed. -/
namespace RWZ.PhysicalCompactInverse
open Set Filter MeasureTheory GreenKernel
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def action (H U : ClassicalSolution A) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t, radialKernel H U x t * f t

/-- Absolute Bochner integrability follows from continuity and compact support. -/
theorem integrable (H U : ClassicalSolution A) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : ℝ) :
    Integrable (fun t => radialKernel H U x t * f t) :=
  (((radialKernel_continuous H U).comp
    (continuous_const.prodMk continuous_id)).mul hf).integrable_of_hasCompactSupport
      hfc.mul_left

/-- Any oriented cutoff containing the source support gives the actual action,
including observation points outside the cutoff. -/
theorem eq_finite (H U : ClassicalSolution A) {f : ℝ → ℂ}
    {a b : ℝ} (hsupp : Function.support f ⊆ Ioc a b) (x : ℝ) :
    action H U f x = finiteKernelIntegral H U f a b x := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  apply hsupp
  exact fun h => ht (by simp [h])

/-- Compact support supplies strict cutoffs around every observation point. -/
theorem exists_cutoff {f : ℝ → ℂ} (hfc : HasCompactSupport f) (x : ℝ) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ Function.support f ⊆ Ioc a b := by
  obtain ⟨l, hl⟩ := hfc.isCompact.bddBelow
  obtain ⟨u, hu⟩ := hfc.isCompact.bddAbove
  refine ⟨min l x - 1, max u x + 1, ?_, ?_, ?_⟩
  · have := min_le_right l x; linarith
  · have := le_max_right u x; linarith
  · intro t ht
    have ht' := subset_tsupport f ht
    have hlt := hl ht'
    have htu := hu ht'
    have := min_le_left l x
    have := le_max_left u x
    exact ⟨by linarith, by linarith⟩

/-- Near any interior point the whole-line integral is exactly the frozen FTC action. -/
theorem locally_eq_finiteAction (H U : ClassicalSolution A) {f : ℝ → ℂ}
    (hf : Continuous f) {a b x : ℝ} (hsupp : Function.support f ⊆ Ioc a b)
    (ha : a < x) (hb : x < b) :
    action H U f =ᶠ[𝓝 x] finiteAction H U f a b := by
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo a b from ⟨ha, hb⟩)] with z hz
  rw [eq_finite H U hsupp, finiteKernelIntegral_eq_action H U hf hz.1.le hz.2.le]

/-- Explicit first derivative; endpoints may be any cutoffs enclosing source
and observer. The source-contact terms cancel in this first row. -/
theorem hasDeriv_explicit (H U : ClassicalSolution A) {f : ℝ → ℂ}
    (hf : Continuous f) {a b x : ℝ} (hsupp : Function.support f ⊆ Ioc a b)
    (ha : a < x) (hb : x < b) :
    HasDerivAt (action H U f)
      ((deriv U.value x * (∫ t in a..x, H.value t * f t) +
        deriv H.value x * (∫ t in x..b, U.value t * f t)) / denominator H U) x :=
  (finiteAction_hasDeriv H U hf a b x).congr_of_eventuallyEq
    (locally_eq_finiteAction H U hf hsupp ha hb)

theorem differentiable (H U : ClassicalSolution A) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Differentiable ℝ (action H U f) := by
  intro x
  obtain ⟨a, b, ha, hb, hsupp⟩ := exists_cutoff hfc x
  exact (hasDeriv_explicit H U hf hsupp ha hb).differentiableAt

/-- The second row is obtained locally by FTC, including the unit jump term. -/
theorem hasDeriv_first (H U : ClassicalSolution A) (hW : denominator H U ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (x : ℝ) :
    HasDerivAt (deriv (action H U f)) (A x * action H U f x + f x) x := by
  obtain ⟨a, b, ha, hb, hsupp⟩ := exists_cutoff hfc x
  have he := locally_eq_finiteAction H U hf hsupp ha hb
  have hfirst : deriv (finiteAction H U f a b) = finiteActionFirst H U f a b :=
    funext (fun z => (finiteAction_hasDeriv H U hf a b z).deriv)
  have hd := finiteActionFirst_hasDeriv H U hW hf a b x
  rw [← hfirst, ← he.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq he.deriv

theorem source (H U : ClassicalSolution A) (hW : denominator H U ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (x : ℝ) :
    deriv (deriv (action H U f)) x = A x * action H U f x + f x :=
  (hasDeriv_first H U hW hf hfc x).deriv

/-- For continuous A and f the integral is a classical C² solution. -/
theorem regularity (H U : ClassicalSolution A) (hW : denominator H U ≠ 0)
    (hA : Continuous A) {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ContDiff ℝ 2 (action H U f) := by
  have hd := differentiable H U hf hfc
  have hd1 : Differentiable ℝ (deriv (action H U f)) :=
    fun x => (hasDeriv_first H U hW hf hfc x).differentiableAt
  have hc2 : Continuous (deriv (deriv (action H U f))) := by
    have he : deriv (deriv (action H U f)) = fun x => A x * action H U f x + f x :=
      funext (source H U hW hf hfc)
    rw [he]
    exact (hA.mul hd.continuous).add hf
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨hd, by simp, ?_⟩
  exact contDiff_one_iff_deriv.mpr ⟨hd1, hc2⟩

/-- ACTUAL physical action on the whole real line; no Born mass restriction. -/
noncomputable def physicalAction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∫ Y, upperPhysicalKernel p ell hell s hs X Y * f Y

/-- Exact actual IN column, with the frozen unit-horizon normalization. -/
noncomputable def physicalIN (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) :
    ClassicalSolution (fun X => s^2 + (physicalPotential p ell X : ℂ)) :=
  Volt.inClassical hs.le (positive_parameter_nonresonant s hs).1
    (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1

/-- Exact actual UP column, with the frozen unit-infinity normalization. -/
noncomputable def physicalUP (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) :
    ClassicalSolution (fun X => s^2 + (physicalPotential p ell X : ℂ)) :=
  Volt.upClassical hs.le (positive_parameter_nonresonant s hs).1
    (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1

theorem physical_eq_action (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (f : ℝ → ℂ) :
    physicalAction p ell hell s hs f = action (physicalIN p ell hell s hs)
      (physicalUP p ell hell s hs) f := rfl

theorem physical_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (X : ℝ) :
    Integrable (fun Y => upperPhysicalKernel p ell hell s hs X Y * f Y) :=
  integrable (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) hf hfc X

theorem physical_eq_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ} {a b : ℝ}
    (hsupp : Function.support f ⊆ Ioc a b) (X : ℝ) :
    physicalAction p ell hell s hs f X =
      finiteKernelIntegral (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) f a b X :=
  eq_finite _ _ hsupp X

/-- The source's compact support alone supplies fixed finite bounds, valid
simultaneously for every observation point on the line. -/
theorem physical_finite_reduction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ} (hfc : HasCompactSupport f) :
    ∃ a b : ℝ, a < b ∧ Function.support f ⊆ Ioc a b ∧
      physicalAction p ell hell s hs f =
        finiteKernelIntegral (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) f a b := by
  obtain ⟨a, b, ha, hb, hsupp⟩ := exists_cutoff hfc 0
  exact ⟨a, b, ha.trans hb, hsupp, funext (physical_eq_finite p ell hell s hs hsupp)⟩


theorem physical_hasDeriv_explicit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ} (hf : Continuous f) {a b X : ℝ}
    (hsupp : Function.support f ⊆ Ioc a b) (ha : a < X) (hb : X < b) :
    HasDerivAt (physicalAction p ell hell s hs f)
      ((deriv (physicalUP p ell hell s hs).value X *
          (∫ Y in a..X, (physicalIN p ell hell s hs).value Y * f Y) +
        deriv (physicalIN p ell hell s hs).value X *
          (∫ Y in X..b, (physicalUP p ell hell s hs).value Y * f Y)) /
        denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)) X :=
  hasDeriv_explicit _ _ hf hsupp ha hb

/-- Actual native final type: only physical domain and explicit source space. -/
theorem physical_inverse (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∀ X, Integrable (fun Y => upperPhysicalKernel p ell hell s hs X Y * f Y)) ∧
    ContDiff ℝ 2 (physicalAction p ell hell s hs f) ∧
    (∀ X, deriv (deriv (physicalAction p ell hell s hs f)) X =
      (s^2 + (physicalPotential p ell X : ℂ)) * physicalAction p ell hell s hs f X + f X) := by
  have hW : denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) ≠ 0 :=
    Volt.physical_all_UHP_W_nonzero p ell hell hs
  refine ⟨physical_integrable p ell hell s hs hf hfc, ?_, ?_⟩
  · exact regularity _ _ hW
      (by have := (physical_potential_properties p ell hell).1; fun_prop) hf hfc
  · exact source _ _ hW hf hfc

/-- Native physical second-row derivative, with nonzero W derived internally. -/
theorem physical_hasDeriv_first (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (X : ℝ) :
    HasDerivAt (deriv (physicalAction p ell hell s hs f))
      ((s^2 + (physicalPotential p ell X : ℂ)) * physicalAction p ell hell s hs f X + f X) X :=
  hasDeriv_first _ _ (Volt.physical_all_UHP_W_nonzero p ell hell hs) hf hfc X


/-- Cutoffs and the explicit first row are supplied from compact support,
so the final derivative theorem has no support-bound premise. -/
theorem physical_first_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (X : ℝ) :
    ∃ a b : ℝ, a < X ∧ X < b ∧ Function.support f ⊆ Ioc a b ∧
      deriv (physicalAction p ell hell s hs f) X =
        finiteActionFirst (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) f a b X := by
  obtain ⟨a, b, ha, hb, hsupp⟩ := exists_cutoff hfc X
  exact ⟨a, b, ha, hb, hsupp, (physical_hasDeriv_explicit p ell hell s hs hf hsupp ha hb).deriv⟩


/-- The same action written with the genuine continued bank kernel. -/
noncomputable def continuedAction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∫ Y, ContinuedUP.green p ell hell σ s X Y * f Y

theorem continued_eq_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) (f : ℝ → ℂ) :
    continuedAction p ell hell σ s f = physicalAction p ell hell s hs f := by
  funext X
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with Y
  rw [ContinuedUP.green_UHP_eq p ell hell hσ hs hd]

theorem continued_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (X : ℝ) :
    Integrable (fun Y => ContinuedUP.green p ell hell σ s X Y * f Y) := by
  simpa only [ContinuedUP.green_UHP_eq p ell hell hσ hs hd] using
    physical_integrable p ell hell s hs hf hfc X

/-- Actual continued-kernel final type also derives integrability and W!=0. -/
theorem continued_inverse (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∀ X, Integrable (fun Y => ContinuedUP.green p ell hell σ s X Y * f Y)) ∧
    ContDiff ℝ 2 (continuedAction p ell hell σ s f) ∧
    (∀ X, deriv (deriv (continuedAction p ell hell σ s f)) X =
      (s^2 + (physicalPotential p ell X : ℂ)) * continuedAction p ell hell σ s f X + f X) := by
  refine ⟨continued_integrable p ell hell hσ hs hd hf hfc, ?_⟩
  rw [continued_eq_physical p ell hell hσ hs hd]
  exact (physical_inverse p ell hell s hs hf hfc).2

/-- Same actual continued columns, same finite integral, any observer. -/
theorem continued_eq_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) {f : ℝ → ℂ} {a b : ℝ}
    (hsupp : Function.support f ⊆ Ioc a b) (X : ℝ) :
    continuedAction p ell hell σ s f X = finiteKernelIntegral
      (ContinuedUP.incoming p ell hell s) (ContinuedUP.classical p ell hell σ s) f a b X :=
  eq_finite _ _ hsupp X

/-- Explicit first derivative using the same continued canonical IN/UP columns. -/
theorem continued_hasDeriv_explicit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) {f : ℝ → ℂ} (hf : Continuous f) {a b X : ℝ}
    (hsupp : Function.support f ⊆ Ioc a b) (ha : a < X) (hb : X < b) :
    HasDerivAt (continuedAction p ell hell σ s f)
      (finiteActionFirst (ContinuedUP.incoming p ell hell s)
        (ContinuedUP.classical p ell hell σ s) f a b X) X :=
  hasDeriv_explicit _ _ hf hsupp ha hb


/-- Bank choice does not change the actual action wherever both genuine
banks obey their physical damping condition. -/
theorem continued_bank_independent (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ τ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hs : 0 < s.re) (hdσ : 0 ≤ (ExteriorJost.damping s σ).re)
    (hdτ : 0 ≤ (ExteriorJost.damping s τ).re) (f : ℝ → ℂ) :
    continuedAction p ell hell σ s f = continuedAction p ell hell τ s f := by
  rw [continued_eq_physical p ell hell hσ hs hdσ,
    continued_eq_physical p ell hell hτ hs hdτ]


/-- Reciprocity dictionary uses precisely the same physical action. -/
theorem physical_reciprocal_action (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) (f : ℝ → ℂ) (X : ℝ) :
    physicalAction p ell hell s hs f X = ∫ Y, upperPhysicalKernel p ell hell s hs Y X * f Y := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with Y
  rw [upper_physical_kernel_reciprocity p ell hell s hs X Y]

namespace Controls
/-- A nonzero continuous compact source, fixed before symbolic evaluation. -/
noncomputable def tent (x : ℝ) : ℂ := (max (1 - |x|) 0 : ℝ)

theorem tent_continuous : Continuous tent := by
  unfold tent
  fun_prop

theorem tent_compact : HasCompactSupport tent := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))
  intro x hx
  have hn : max (1 - |x|) 0 ≠ 0 := fun h => hx (by simp [tent, h])
  have hp : 0 < 1 - |x| := by
    by_contra hh
    exact hn (max_eq_right (le_of_not_gt hh))
  have hb := abs_lt.mp (show |x| < 1 by linarith)
  exact ⟨hb.1.le, hb.2.le⟩

@[simp] theorem tent_zero : tent 0 = 1 := by norm_num [tent]

noncomputable def freeIN :=
  Volt.inClassical (V := fun _ => 0) (s := 1) (by norm_num) one_ne_zero (by simp) continuous_const

noncomputable def freeUP :=
  Volt.upClassical (V := fun _ => 0) (s := 1) (by norm_num) one_ne_zero (by simp) continuous_const

theorem free_W : denominator freeIN freeUP = -2 := by
  have hI : freeIN.value = fun X : ℝ => Complex.exp (X:ℂ) := by
    funext X
    change complexHorizonIN (fun _ => 0) 1 X = _
    rw [Volt.Controls.free_actual_IN]
    simp
  have hU : freeUP.value = fun X : ℝ => Complex.exp (-(X:ℂ)) := by
    funext X
    change complexHorizonIN (fun _ => 0) 1 (-X) = _
    rw [Volt.Controls.free_actual_IN]
    simp
  unfold denominator wronskianAt
  rw [hI, hU]
  have he : (fun X : ℝ => Complex.exp (X:ℂ)) = fun X : ℝ => Complex.exp (1*(X:ℂ)) := by simp
  have he' : (fun X : ℝ => Complex.exp (-(X:ℂ))) = fun X : ℝ => Complex.exp ((-1)*(X:ℂ)) := by simp
  rw [he, he', (complex_horizon_exp_derivative 1 0).deriv,
    (complex_horizon_exp_derivative (-1) 0).deriv]
  norm_num [RWZ.wronskian]

/-- Known free +source through the same whole-line integral entry point. -/
theorem free_source :
    deriv (deriv (action freeIN freeUP tent)) 0 - action freeIN freeUP tent 0 = 1 := by
  rw [source freeIN freeUP (by rw [free_W]; norm_num) tent_continuous tent_compact]
  simp

/-- Wrong sign is rejected at a fixed nonzero source value. -/
theorem wrong_source_sign_rejected :
    deriv (deriv (action freeIN freeUP tent)) 0 - action freeIN freeUP tent 0 ≠ -1 := by
  rw [free_source]
  norm_num

/-- Omitting the derivative jump would incorrectly produce a zero source. -/
theorem omitted_jump_rejected :
    deriv (deriv (action freeIN freeUP tent)) 0 - action freeIN freeUP tent 0 ≠ 0 := by
  rw [free_source]
  exact one_ne_zero

/-- Actual RW point outside the old mass domain; same native integral theorem. -/
theorem actual_RW_beyond_Born (X : ℝ) :
    deriv (deriv (physicalAction .axial 2 (by decide) 1 (by norm_num) tent)) X =
      (1 + (physicalPotential .axial 2 X : ℂ)) *
        physicalAction .axial 2 (by decide) 1 (by norm_num) tent X + tent X := by
  simpa using (physical_inverse .axial 2 (by decide) 1 (by norm_num) tent_continuous tent_compact).2.2 X

/-- The actual physical RW source, not only the free fixture, detects both corruptions. -/
theorem actual_RW_source_value :
    deriv (deriv (physicalAction .axial 2 (by decide) 1 (by norm_num) tent)) 0 -
      (1 + (physicalPotential .axial 2 0 : ℂ)) *
        physicalAction .axial 2 (by decide) 1 (by norm_num) tent 0 = 1 := by
  rw [actual_RW_beyond_Born]
  simp

theorem actual_wrong_sign_rejected :
    deriv (deriv (physicalAction .axial 2 (by decide) 1 (by norm_num) tent)) 0 -
      (1 + (physicalPotential .axial 2 0 : ℂ)) *
        physicalAction .axial 2 (by decide) 1 (by norm_num) tent 0 ≠ -1 := by
  rw [actual_RW_source_value]
  norm_num

theorem actual_omitted_jump_rejected :
    deriv (deriv (physicalAction .axial 2 (by decide) 1 (by norm_num) tent)) 0 -
      (1 + (physicalPotential .axial 2 0 : ℂ)) *
        physicalAction .axial 2 (by decide) 1 (by norm_num) tent 0 ≠ 0 := by
  rw [actual_RW_source_value]
  exact one_ne_zero


theorem old_Born_domain_rejected : ¬ potentialMass (physicalPotential .axial 2) < ‖(1:ℂ)‖ :=
  Volt.Controls.old_domain_fails_at_one

/-- The same native target also holds for the actual polar potential. -/
theorem actual_Z_source (X : ℝ) :
    deriv (deriv (physicalAction .polar 2 (by decide) 1 (by norm_num) tent)) X =
      (1 + (physicalPotential .polar 2 X : ℂ)) *
        physicalAction .polar 2 (by decide) 1 (by norm_num) tent X + tent X := by
  simpa using (physical_inverse .polar 2 (by decide) 1 (by norm_num) tent_continuous tent_compact).2.2 X
end Controls

end RWZ.PhysicalCompactInverse
#print axioms RWZ.PhysicalCompactInverse.physical_inverse
#print axioms RWZ.PhysicalCompactInverse.continued_inverse
