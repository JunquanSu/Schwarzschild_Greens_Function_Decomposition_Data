import RWZ.PhysicalFrobenius
import RWZ.HorizonCoefficientRemainder
import Mathlib.Analysis.Meromorphic.Basic

namespace RWZ
open Complex Finset Filter
open scoped Topology

/-- The actual recursively constructed unit coefficients in z=-exp X.
Values at a pole use field division by zero; meromorphy ignores those values. -/
noncomputable def physicalFrobeniusCoeff (w : ℕ → ℂ) (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (w (n+1) + ∑ l : Fin n,
      w (n+1-(l.val+1))*physicalFrobeniusCoeff w s (l.val+1)) /
      (((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)+2*s))
termination_by n => n

theorem physical_frobenius_unit (w : ℕ → ℂ) (s : ℂ) : physicalFrobeniusCoeff w s 0 = 1 := by
  rw [physicalFrobeniusCoeff]

theorem physical_frobenius_step (w : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    physicalFrobeniusCoeff w s (n+1) =
      (w (n+1)+∑ l ∈ Ico 1 (n+1), w (n+1-l)*physicalFrobeniusCoeff w s l) /
        (((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)+2*s)) := by
  rw [physicalFrobeniusCoeff]
  congr 2
  rw [sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using (Fin.sum_univ_eq_sum_range
    (fun l => w (n+1-(l+1))*physicalFrobeniusCoeff w s (l+1)) n)

theorem physical_frobenius_recurrence (w : ℕ → ℂ) (s : ℂ) {m : ℕ}
    (hm : 0 < m) (hs : (m:ℂ)+2*s ≠ 0) :
    (m:ℂ)*((m:ℂ)+2*s)*physicalFrobeniusCoeff w s m =
      w m+∑ l ∈ Ico 1 m, w (m-l)*physicalFrobeniusCoeff w s l := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [physical_frobenius_step]
  exact mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hs)

private theorem meromorphic_fin_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (h : ∀ i ∈ t, MeromorphicAt (f i) s) : MeromorphicAt (fun z => ∑ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using MeromorphicAt.const (0:ℂ) s
  | @insert i t hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add'
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Every constructed coefficient is meromorphic on the whole s-plane.
No resonance exclusions and no residue bound occur among the premises. -/
theorem physical_frobenius_meromorphic (w : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    MeromorphicAt (fun z => physicalFrobeniusCoeff w z m) s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [physical_frobenius_unit] using MeromorphicAt.const (1:ℂ) s
    | succ n =>
      simp only [physical_frobenius_step]
      apply MeromorphicAt.div'
      · apply MeromorphicAt.add' (MeromorphicAt.const _ _)
        apply meromorphic_fin_sum
        intro l hl
        exact (MeromorphicAt.const _ _).mul' (ih l (mem_Ico.mp hl).2)
      · exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).meromorphicAt

/-- Exact signed recurrence consumed by the H8 finite stability theorems. -/
theorem physical_frobenius_resonant_prefix (w : ℕ → ℂ) (N m : ℕ)
    (hm : 0 < m) (hmN : m < N) :
    (m:ℂ)*((N:ℂ)-m)*physicalFrobeniusCoeff w (-(N:ℂ)/2) m =
      -(w m+∑ l ∈ Ico 1 m, w (m-l)*physicalFrobeniusCoeff w (-(N:ℂ)/2) l) := by
  have hs : (m:ℂ)+2*(-(N:ℂ)/2) ≠ 0 := by
    have hmn : (m:ℂ) ≠ (N:ℂ) := by exact_mod_cast hmN.ne
    intro he
    apply hmn
    linear_combination he
  have hr := physical_frobenius_recurrence w (-(N:ℂ)/2) hm hs
  linear_combination -hr

end RWZ
