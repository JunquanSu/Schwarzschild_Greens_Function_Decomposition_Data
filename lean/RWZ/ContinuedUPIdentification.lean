import RWZ.ContinuedUPSpace
import RWZ.ContinuedUPFrequency
import RWZ.GreenKernelClosedContinuationKernel

namespace RWZ.ContinuedUP
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

theorem real_shift_damping_re (s : ℂ) (σ a : ℝ) :
    (damping (s+(a:ℂ)) σ).re = (damping s σ).re := by
  simp [damping,speed,Complex.mul_re,Complex.mul_im]

/-- Actual two-row anchor identification extends to Re(s)=0 using a
genuine positive-real approach and the actual closed continuities.
No growing endpoint uniqueness is used on the real boundary. -/
theorem seed_eq_UP_closed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    (outgoingJost p ell 1 σ s 0,outgoingPrime p ell 1 σ s 0) =
      ((Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value 1,
        deriv (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value 1) := by
  let q := ClosedContinuation.rightApproach s
  have hpos (n : ℕ) : 0 < (q n).re := ClosedContinuation.rightApproach_positive hs n
  have hqd (n : ℕ) : 0 ≤ (damping (q n) σ).re := by
    change 0 ≤ (damping (s+((1/((n:ℝ)+1):ℝ):ℂ)) σ).re
    rwa [real_shift_damping_re]
  have hmem (n : ℕ) : q n ∈ closedRayDamping σ :=
    ⟨hqd n,by intro he; have hp := hpos n; simp [he] at hp⟩
  have hq : Tendsto q atTop (𝓝[closedRayDamping σ] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨ClosedContinuation.rightApproach_tendsto s,
      Eventually.of_forall hmem⟩
  have hc := outgoing_closed_parameter_continuous p ell hell (by norm_num : (0:ℝ)<1) hσ 0
  have hseed := ((hc.1.prodMk hc.2) s ⟨hd,hs0⟩).tendsto.comp hq
  have hUP := (ClosedContinuation.up_full_state_closed_continuous
    (physical_potential_properties p ell hell).2.1 (physical_potential_properties p ell hell).1
    1 s ⟨hs,hs0⟩).tendsto.comp (ClosedContinuation.rightApproach_tendstoWithin hs)
  have hmatch (n : ℕ) := outgoing_up_state_overlap p ell hell
    (by norm_num : (0:ℝ)<1) hσ (hpos n) (hqd n)
  have hlim : Tendsto (fun n => (outgoingJost p ell 1 σ (q n) 0,
      outgoingPrime p ell 1 σ (q n) 0)) atTop
      (𝓝 ((Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value 1,
        deriv (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value 1)) := by
    apply hUP.congr'
    exact Eventually.of_forall (fun n => (Prod.ext (hmatch n).1 (hmatch n).2).symm)
  exact tendsto_nhds_unique hseed hlim

/-- Global identification is a finite-state IVP theorem, including all
negative real spatial points and the nonzero real-frequency boundary. -/
theorem state_eq_UP_closed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    state p ell σ s X =
      ((Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value X,
        deriv (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value X) := by
  let U := Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
    (physical_potential_properties p ell hell).1
  unfold state
  rw [seed_eq_UP_closed p ell hell hσ hs hs0 hd]
  exact physical_radial_propagator_reproduces (physical_potential_properties p ell hell).1
    s 1 U.hasDeriv_value U.hasDeriv_first X

theorem value_eq_UP_closed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    value p ell σ s =
      (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value :=
  funext (fun X => congrArg Prod.fst (state_eq_UP_closed p ell hell hσ hs hs0 hd X))

theorem first_eq_UP_closed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    first p ell σ s X =
      deriv (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value X :=
  congrArg Prod.snd (state_eq_UP_closed p ell hell hσ hs hs0 hd X)

/-- The two admissible banks cover EVERY nonzero closed UHP parameter.
The theorem chooses a valid bank; it does not equate two lower-bank values. -/
theorem closed_UP_coverage (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    ∃ σ : ℝ, (σ=1 ∨ σ=-1) ∧ 0 ≤ (damping s σ).re ∧
      value p ell σ s =
        (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
          (physical_potential_properties p ell hell).1).value := by
  by_cases hi : s.im ≤ 0
  · have hd : 0 ≤ (damping s 1).re := by simp [damping,speed,Complex.mul_re]; linarith
    exact ⟨1,Or.inl rfl,hd,value_eq_UP_closed p ell hell (Or.inl rfl) hs hs0 hd⟩
  · have hd : 0 ≤ (damping s (-1)).re := by simp [damping,speed,Complex.mul_re]; linarith
    exact ⟨-1,Or.inr rfl,hd,value_eq_UP_closed p ell hell (Or.inr rfl) hs hs0 hd⟩

theorem banks_agree_positive_axis (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 < s.re) (hi : s.im = 0) :
    value p ell 1 s = value p ell (-1) s := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hd1 : 0 ≤ (damping s 1).re := by simp [damping,speed,Complex.mul_re,hi]
  have hdm : 0 ≤ (damping s (-1)).re := by simp [damping,speed,Complex.mul_re,hi]
  exact (value_eq_UP_closed p ell hell (Or.inl rfl) hs.le hs0 hd1).trans
    (value_eq_UP_closed p ell hell (Or.inr rfl) hs.le hs0 hdm).symm

end RWZ.ContinuedUP

#print axioms RWZ.ContinuedUP.seed_eq_UP_closed
#print axioms RWZ.ContinuedUP.state_eq_UP_closed
#print axioms RWZ.ContinuedUP.closed_UP_coverage
