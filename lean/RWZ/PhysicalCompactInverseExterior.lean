import RWZ.PhysicalCompactInverse

/-! Separately frozen exterior refinement. The original integral inverse
is preserved byte-for-byte; this module adds radiation rows and uniqueness
only in the explicit outgoing class. -/
namespace RWZ.PhysicalCompactInverse
open Set Filter MeasureTheory GreenKernel
open scoped Topology
variable {A : ℝ → ℂ}

/-- Exact exterior factorization: the compact source is entirely left of X. -/
theorem exterior_right (H U : ClassicalSolution A) (f : ℝ → ℂ) {b x : ℝ}
    (hsupp : Function.support f ⊆ Iic b) (hx : b ≤ x) :
    action H U f x = U.value x / denominator H U * (∫ t, H.value t * f t) := by
  calc
    _ = ∫ t, (U.value x / denominator H U) * (H.value t * f t) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      by_cases ht : f t = 0
      · simp [ht]
      · change kernel H.value U.value (denominator H U) x t * f t = _
        rw [kernel_of_ge _ _ _ ((hsupp ht).trans hx)]
        ring
    _ = _ := MeasureTheory.integral_const_mul _ _

/-- Exact exterior factorization: the compact source is entirely right of X. -/
theorem exterior_left (H U : ClassicalSolution A) (f : ℝ → ℂ) {a x : ℝ}
    (hsupp : Function.support f ⊆ Ici a) (hx : x ≤ a) :
    action H U f x = H.value x / denominator H U * (∫ t, U.value t * f t) := by
  calc
    _ = ∫ t, (H.value x / denominator H U) * (U.value t * f t) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with t
      by_cases ht : f t = 0
      · simp [ht]
      · change kernel H.value U.value (denominator H U) x t * f t = _
        rw [kernel_of_le _ _ _ (hx.trans (hsupp ht))]
        ring
    _ = _ := MeasureTheory.integral_const_mul _ _

theorem exterior_right_hasDeriv (H U : ClassicalSolution A) (f : ℝ → ℂ) {b x : ℝ}
    (hsupp : Function.support f ⊆ Iic b) (hx : b < x) :
    HasDerivAt (action H U f)
      (deriv U.value x / denominator H U * (∫ t, H.value t * f t)) x := by
  apply (((U.hasDeriv_value x).div_const (denominator H U)).mul_const
    (∫ t, H.value t * f t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
  exact exterior_right H U f hsupp hz.le

theorem exterior_left_hasDeriv (H U : ClassicalSolution A) (f : ℝ → ℂ) {a x : ℝ}
    (hsupp : Function.support f ⊆ Ici a) (hx : x < a) :
    HasDerivAt (action H U f)
      (deriv H.value x / denominator H U * (∫ t, U.value t * f t)) x := by
  apply (((H.hasDeriv_value x).div_const (denominator H U)).mul_const
    (∫ t, U.value t * f t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
  exact exterior_left H U f hsupp hz.le


/-- A homogeneous solution in the explicit outgoing class is zero. This
uses the conserved W and scalar IVP uniqueness, not an operator framework. -/
theorem outgoing_homogeneous_unique (hA : Continuous A) (H U G : ClassicalSolution A)
    (hW : denominator H U ≠ 0) (cL cR : ℂ)
    (hL : G.value =ᶠ[atBot] fun X => cL * H.value X)
    (hR : G.value =ᶠ[atTop] fun X => cR * U.value X) : G.value = 0 := by
  have hHG : denominator H G = 0 := by
    obtain ⟨a,ha⟩ := eventually_atBot.mp hL
    have he : G.value =ᶠ[𝓝 (a-1)] fun X => cL * H.value X := by
      filter_upwards [isOpen_Iio.mem_nhds (show a-1<a by linarith)] with z hz
      exact ha z hz.le
    have hx := he.eq_of_nhds
    have hx' := he.deriv_eq
    let x := a-1
    rw [← wronskianAt_eq_denominator H G x]
    dsimp only [wronskianAt, RWZ.wronskian]
    rw [hx,hx',((H.hasDeriv_value x).const_mul cL).deriv]
    ring
  have hGU : denominator G U = 0 := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp hR
    have he : G.value =ᶠ[𝓝 (a+1)] fun X => cR * U.value X := by
      filter_upwards [isOpen_Ioi.mem_nhds (show a<a+1 by linarith)] with z hz
      exact ha z hz.le
    have hx := he.eq_of_nhds
    have hx' := he.deriv_eq
    let x := a+1
    rw [← wronskianAt_eq_denominator G U x]
    dsimp only [wronskianAt, RWZ.wronskian]
    rw [hx,hx',((U.hasDeriv_value x).const_mul cR).deriv]
    ring
  have h0 : G.value 0 = 0 := by
    have hz : denominator H U * G.value 0 = 0 := by
      dsimp only [denominator, wronskianAt, RWZ.wronskian] at hHG hGU ⊢
      linear_combination U.value 0 * hHG + H.value 0 * hGU
    exact (mul_eq_zero.mp hz).resolve_left hW
  have h1 : deriv G.value 0 = 0 := by
    have hz : denominator H U * deriv G.value 0 = 0 := by
      dsimp only [denominator, wronskianAt, RWZ.wronskian] at hHG hGU ⊢
      linear_combination deriv U.value 0 * hHG + deriv H.value 0 * hGU
    exact (mul_eq_zero.mp hz).resolve_left hW
  apply complex_scalar_ode_initial_unique hA G.hasDeriv_value G.hasDeriv_first
    (f := G.value) (g := fun _ => 0) (fun X => by simpa using hasDerivAt_const X (0:ℂ))
    (fun X => by simpa using hasDerivAt_const X (0:ℂ)) 0
  · exact h0
  · simpa using h1


/-- The two source moments in exterior radiation amplitudes are derived integrable. -/
theorem physical_moments_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun Y => (physicalIN p ell hell s hs).value Y * f Y) ∧
    Integrable (fun Y => (physicalUP p ell hell s hs).value Y * f Y) :=
  ⟨((physicalIN p ell hell s hs).regularity.continuous.mul hf).integrable_of_hasCompactSupport hfc.mul_left,
    ((physicalUP p ell hell s hs).regularity.continuous.mul hf).integrable_of_hasCompactSupport hfc.mul_left⟩

/-- Both exact exterior value and derivative rows. Only physical/source
conditions are inputs; compact support supplies every bound and amplitude. -/
theorem physical_exterior_factorization (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (_hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ a b : ℝ, a < b ∧ Function.support f ⊆ Ioc a b ∧
      (∀ X, b < X →
        physicalAction p ell hell s hs f X = (physicalUP p ell hell s hs).value X /
          denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) *
            (∫ Y, (physicalIN p ell hell s hs).value Y * f Y) ∧
        deriv (physicalAction p ell hell s hs f) X = deriv (physicalUP p ell hell s hs).value X /
          denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) *
            (∫ Y, (physicalIN p ell hell s hs).value Y * f Y)) ∧
      (∀ X, X < a →
        physicalAction p ell hell s hs f X = (physicalIN p ell hell s hs).value X /
          denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) *
            (∫ Y, (physicalUP p ell hell s hs).value Y * f Y) ∧
        deriv (physicalAction p ell hell s hs f) X = deriv (physicalIN p ell hell s hs).value X /
          denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs) *
            (∫ Y, (physicalUP p ell hell s hs).value Y * f Y)) := by
  obtain ⟨a, b, ha, hb, hsupp⟩ := exists_cutoff hfc 0
  have hr : Function.support f ⊆ Iic b := fun _ h => (hsupp h).2
  have hl : Function.support f ⊆ Ici a := fun _ h => (hsupp h).1.le
  refine ⟨a, b, ha.trans hb, hsupp, ?_, ?_⟩
  · intro X hX
    exact ⟨exterior_right _ _ f hr hX.le, (exterior_right_hasDeriv _ _ f hr hX).deriv⟩
  · intro X hX
    exact ⟨exterior_left _ _ f hl hX.le, (exterior_left_hasDeriv _ _ f hl hX).deriv⟩


/-- Actual right radiation value and first row, with their derived source amplitude. -/
theorem physical_right_radiation (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    let c := (∫ Y, (physicalIN p ell hell s hs).value Y * f Y) /
      denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)
    Tendsto (fun X => physicalAction p ell hell s hs f X / Complex.exp (-s*(X:ℂ))) atTop (𝓝 c) ∧
    Tendsto (fun X => deriv (physicalAction p ell hell s hs f) X /
      (-s*Complex.exp (-s*(X:ℂ)))) atTop (𝓝 c) := by
  dsimp only
  obtain ⟨a,b,_,_,hr,_⟩ := physical_exterior_factorization p ell hell s hs hf hfc
  have hu := upper_kernel_up_unit hs (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
  constructor
  · have ht := hu.1.mul_const ((∫ Y, (physicalIN p ell hell s hs).value Y * f Y) /
        denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop b] with X hX
    rw [(hr X hX).1]
    change (physicalUP p ell hell s hs).value X / _ * _ = _
    ring
  · have ht := hu.2.mul_const ((∫ Y, (physicalIN p ell hell s hs).value Y * f Y) /
        denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop b] with X hX
    rw [(hr X hX).2]
    change deriv (physicalUP p ell hell s hs).value X / _ * _ = _
    ring

/-- Actual left radiation value and first row, with their derived source amplitude. -/
theorem physical_left_radiation (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    let c := (∫ Y, (physicalUP p ell hell s hs).value Y * f Y) /
      denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)
    Tendsto (fun X => physicalAction p ell hell s hs f X / Complex.exp (s*(X:ℂ))) atBot (𝓝 c) ∧
    Tendsto (fun X => deriv (physicalAction p ell hell s hs f) X /
      (s*Complex.exp (s*(X:ℂ)))) atBot (𝓝 c) := by
  dsimp only
  obtain ⟨a,b,_,_,_,hl⟩ := physical_exterior_factorization p ell hell s hs hf hfc
  have hu := upper_kernel_in_unit hs (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
  constructor
  · have ht := hu.1.mul_const ((∫ Y, (physicalUP p ell hell s hs).value Y * f Y) /
        denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot a] with X hX
    rw [(hl X hX).1]
    change (physicalIN p ell hell s hs).value X / _ * _ = _
    ring
  · have ht := hu.2.mul_const ((∫ Y, (physicalUP p ell hell s hs).value Y * f Y) /
        denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs))
    simp only [one_mul] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot a] with X hX
    rw [(hl X hX).2]
    change deriv (physicalIN p ell hell s hs).value X / _ * _ = _
    ring


/-- Actual nonzero W discharges homogeneous outgoing-class uniqueness. -/
theorem physical_homogeneous_outgoing_unique (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re)
    (G : ClassicalSolution (fun X => s^2 + (physicalPotential p ell X : ℂ)))
    (cL cR : ℂ)
    (hL : G.value =ᶠ[atBot] fun X => cL * (physicalIN p ell hell s hs).value X)
    (hR : G.value =ᶠ[atTop] fun X => cR * (physicalUP p ell hell s hs).value X) :
    G.value = 0 :=
  outgoing_homogeneous_unique (by have := (physical_potential_properties p ell hell).1; fun_prop)
    _ _ G (Volt.physical_all_UHP_W_nonzero p ell hell hs) cL cR hL hR


/-- Uniqueness of the constructed inverse in the explicit outgoing class:
a competing C² source solution that is exactly an IN multiple on the left
and a UP multiple on the right equals the actual integral action. -/
theorem physical_outgoing_unique (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (g : ℝ → ℂ)
    (hg : ContDiff ℝ 2 g)
    (hgeq : ∀ X, deriv (deriv g) X = (s^2 + (physicalPotential p ell X : ℂ))*g X + f X)
    (cL cR : ℂ)
    (hL : g =ᶠ[atBot] fun X => cL * (physicalIN p ell hell s hs).value X)
    (hR : g =ᶠ[atTop] fun X => cR * (physicalUP p ell hell s hs).value X) :
    g = physicalAction p ell hell s hs f := by
  let d : ℝ → ℂ := fun X => g X - physicalAction p ell hell s hs f X
  have hd (X : ℝ) : HasDerivAt d
      (deriv g X - deriv (physicalAction p ell hell s hs f) X) X :=
    ((hg.differentiable (by norm_num) X).hasDerivAt).sub
      ((differentiable _ _ hf hfc X).hasDerivAt)
  have hed : deriv d = fun X => deriv g X - deriv (physicalAction p ell hell s hs f) X :=
    funext (fun X => (hd X).deriv)
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hgg (X : ℝ) : HasDerivAt (deriv g)
      ((s^2 + (physicalPotential p ell X : ℂ))*g X + f X) X := by
    rw [← hgeq X]
    exact (hg1.differentiable (by norm_num) X).hasDerivAt
  have hdd (X : ℝ) : HasDerivAt (deriv d)
      ((s^2 + (physicalPotential p ell X : ℂ))*d X) X := by
    rw [hed]
    convert (hgg X).sub (physical_hasDeriv_first p ell hell s hs hf hfc X) using 1
    dsimp [d]
    ring
  let G : ClassicalSolution (fun X => s^2 + (physicalPotential p ell X : ℂ)) :=
    classicalOfState (by have := (physical_potential_properties p ell hell).1; fun_prop)
      d (fun X => by rw [hed]; exact hd X) hdd
  obtain ⟨a,b,_,_,hr,hl⟩ := physical_exterior_factorization p ell hell s hs hf hfc
  let mL := (∫ Y, (physicalUP p ell hell s hs).value Y * f Y) /
    denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)
  let mR := (∫ Y, (physicalIN p ell hell s hs).value Y * f Y) /
    denominator (physicalIN p ell hell s hs) (physicalUP p ell hell s hs)
  have hdL : G.value =ᶠ[atBot] fun X => (cL-mL) * (physicalIN p ell hell s hs).value X := by
    filter_upwards [hL, eventually_lt_atBot a] with X hgX hX
    change g X - physicalAction p ell hell s hs f X = _
    rw [hgX, (hl X hX).1]
    dsimp [mL]
    ring
  have hdR : G.value =ᶠ[atTop] fun X => (cR-mR) * (physicalUP p ell hell s hs).value X := by
    filter_upwards [hR, eventually_gt_atTop b] with X hgX hX
    change g X - physicalAction p ell hell s hs f X = _
    rw [hgX, (hr X hX).1]
    dsimp [mR]
    ring
  have hz := physical_homogeneous_outgoing_unique p ell hell s hs G (cL-mL) (cR-mR) hdL hdR
  funext X
  exact sub_eq_zero.mp (congrFun hz X)



end RWZ.PhysicalCompactInverse
#print axioms RWZ.PhysicalCompactInverse.physical_exterior_factorization
#print axioms RWZ.PhysicalCompactInverse.physical_right_radiation
#print axioms RWZ.PhysicalCompactInverse.physical_left_radiation
#print axioms RWZ.PhysicalCompactInverse.physical_outgoing_unique
