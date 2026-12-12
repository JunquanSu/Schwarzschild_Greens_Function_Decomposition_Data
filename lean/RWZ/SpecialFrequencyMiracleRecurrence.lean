import RWZ.SpecialFrequencyMiracleSeed

namespace RWZ
open PowerSeries Finset

/-- Pure finite comparison. This is a helper, not a physical input premise
of the final miracle theorem: its recurrence will be derived from the seed. -/
theorem miracle_prefix_unique (w b : ℕ → ℂ) (N : ℕ) (hb0 : b 0 = 1)
    (hb : ∀ m : ℕ, 0 < m → (m:ℂ)*((m:ℂ)-(N:ℂ))*b m =
      w m+∑ l ∈ Ico 1 m, w (m-l)*b l) :
    ∀ m, m < N → b m = physicalFrobeniusCoeff w (-(N:ℂ)/2) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hmN
    by_cases hm : m = 0
    · subst m
      simpa only [physical_frobenius_unit] using hb0
    have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    have hnC : (m:ℂ) ≠ (N:ℂ) := by exact_mod_cast hmN.ne
    have hd : (m:ℂ)+2*(-(N:ℂ)/2) ≠ 0 := by
      intro h
      apply hnC
      linear_combination h
    apply mul_left_cancel₀ (mul_ne_zero hmC (sub_ne_zero.mpr hnC))
    have hr := physical_frobenius_recurrence w (-(N:ℂ)/2) hm0 hd
    rw [show (m:ℂ)+2*(-(N:ℂ)/2) = (m:ℂ)-(N:ℂ) by ring] at hr
    rw [hb m hm0,hr]
    congr 1
    apply sum_congr rfl
    intro l hl
    rw [ih l (mem_Ico.mp hl).2 (lt_trans (mem_Ico.mp hl).2 hmN)]

theorem miracle_residue_of_seed_recurrence (w b : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hb0 : b 0 = 1)
    (hb : ∀ m : ℕ, 0 < m → (m:ℂ)*((m:ℂ)-(N:ℂ))*b m =
      w m+∑ l ∈ Ico 1 m, w (m-l)*b l) :
    physicalFrobeniusResidue w N = 0 ∧ physicalSourceResidue w N = 0 := by
  have hp := miracle_prefix_unique w b N hb0 hb
  have hrec := hb N hN
  simp only [sub_self,mul_zero,zero_mul] at hrec
  have hs : (∑ l ∈ Ico 1 N, w (N-l)*b l) =
      ∑ l ∈ Ico 1 N, w (N-l)*physicalFrobeniusCoeff w (-(N:ℂ)/2) l := by
    apply sum_congr rfl
    intro l hl
    rw [hp l (mem_Ico.mp hl).2]
  rw [hs] at hrec
  have hz : physicalFrobeniusResidue w N = 0 := by
    unfold physicalFrobeniusResidue horizonObstruction
    rw [←hrec]
    simp
  exact ⟨hz,by simp only [physicalSourceResidue,hz,mul_zero]⟩

end RWZ
