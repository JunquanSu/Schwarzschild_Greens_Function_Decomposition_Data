import RWZ.PhysicalFrobeniusRecurrence

namespace RWZ
open Complex Finset Filter
open scoped Topology

private theorem residue_cancel (A S U : ℂ) (hA : A ≠ 0) (hS : A+2*S ≠ 0) :
    U/(2*A) = (S+A/2)*(U/(A*(A+2*S))) := by
  field_simp [hA,hS]
  <;> ring

private theorem analytic_fin_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (h : ∀ i ∈ t, AnalyticAt ℂ (f i) s) : AnalyticAt ℂ (fun z => ∑ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) s)
  | @insert i t hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- All coefficients strictly below a resonance are regular there. -/
theorem physical_frobenius_prefix_analytic (w : ℕ → ℂ) (N m : ℕ) (hmN : m < N) :
    AnalyticAt ℂ (fun s => physicalFrobeniusCoeff w s m) (-(N:ℂ)/2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [physical_frobenius_unit] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) (-(N:ℂ)/2))
    | succ n =>
      simp only [physical_frobenius_step]
      apply AnalyticAt.div
      · apply AnalyticAt.add analyticAt_const
        apply analytic_fin_sum
        intro l hl
        exact analyticAt_const.mul (ih l (mem_Ico.mp hl).2 (lt_trans (mem_Ico.mp hl).2 hmN))
      · fun_prop
      · apply mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
        have hne : ((n+1:ℕ):ℂ) ≠ (N:ℂ) := by exact_mod_cast hmN.ne
        intro he
        apply hne
        linear_combination he

noncomputable def physicalFrobeniusNumerator (w : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  w N+∑ l ∈ Ico 1 N, w (N-l)*physicalFrobeniusCoeff w s l

noncomputable def physicalFrobeniusResidue (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  horizonObstruction w (physicalFrobeniusCoeff w (-(N:ℂ)/2)) N

theorem physical_frobenius_numerator_analytic (w : ℕ → ℂ) (N : ℕ) :
    AnalyticAt ℂ (physicalFrobeniusNumerator w N) (-(N:ℂ)/2) := by
  apply AnalyticAt.add analyticAt_const
  apply analytic_fin_sum
  intro l hl
  exact analyticAt_const.mul (physical_frobenius_prefix_analytic w N l (mem_Ico.mp hl).2)

/-- A genuine punctured-neighborhood residue limit, not a named finite formula.
The factor two is obtained by cancelling m+2s at s=-N/2. -/
theorem physical_frobenius_residue_limit (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusCoeff w s N)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (physicalFrobeniusResidue w N)) := by
  have hc : ContinuousAt (fun s => physicalFrobeniusNumerator w N s/(2*(N:ℂ))) (-(N:ℂ)/2) :=
    (physical_frobenius_numerator_analytic w N).continuousAt.div_const _
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {-(N:ℂ)/2}ᶜ))
  change Tendsto _ _ (𝓝 (physicalFrobeniusNumerator w N (-(N:ℂ)/2)/(2*(N:ℂ))))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ -(N:ℂ)/2 := hs
  have hd : (N:ℂ)+2*s ≠ 0 := by
    intro he
    apply hs'
    linear_combination he/2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [physical_frobenius_step]
  unfold physicalFrobeniusNumerator
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact residue_cancel _ _ _ hn hd

/-- Physical instantiations take actual Taylor data as input, never an
assumed error bound on the answer. -/
theorem physical_rw_frobenius_residue (L : ℝ) (N : ℕ) (hN : 0 < N) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusCoeff (physicalRWCoeff L) s N)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (physicalFrobeniusResidue (physicalRWCoeff L) N)) :=
  physical_frobenius_residue_limit _ N hN

theorem physical_zerilli_frobenius_residue (lam : ℝ) (N : ℕ) (hN : 0 < N) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusCoeff (physicalZerilliCoeff lam) s N)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (physicalFrobeniusResidue (physicalZerilliCoeff lam) N)) :=
  physical_frobenius_residue_limit _ N hN

end RWZ
