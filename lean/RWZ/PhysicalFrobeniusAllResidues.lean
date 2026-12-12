import RWZ.PhysicalFrobeniusReflection

namespace RWZ
open Complex Finset Filter PowerSeries
open scoped Topology

/-- Every Laurent residue coefficient equals the corresponding coefficient
of R_N z^N B(N/2,z). In particular all coefficient poles are at most simple.
This theorem does not exchange an infinite sum with a parameter limit. -/
theorem physical_frobenius_all_residue_limits (w : ℕ → ℂ) (N : ℕ)
    (hw : w 0 = 0) (hN : 0 < N) (m : ℕ) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m)
      (𝓝[≠] (-(N:ℂ)/2))
      (𝓝 (coeff ℂ m (physicalReflectedResidueSeries w N))) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hmN : m < N
    · rw [physical_reflected_residue_prefix w N m hmN]
      have h := (physical_frobenius_prefix_analytic w N m hmN).continuousAt.tendsto
      have hz : Tendsto (fun s : ℂ => s+(N:ℂ)/2) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
        convert (tendsto_id.mono_left nhdsWithin_le_nhds).add_const ((N:ℂ)/2) using 1 <;> ring
      simpa using hz.mul (h.mono_left nhdsWithin_le_nhds)
    · by_cases he : m = N
      · subst m
        rw [physical_reflected_residue_unit]
        exact physical_frobenius_residue_limit w N hN
      · have hm : 0 < m := by omega
        have hmn : (m:ℂ)-(N:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
        have hd : (m:ℂ)*((m:ℂ)-(N:ℂ)) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast hm.ne') hmn
        have hz : Tendsto (fun s : ℂ => s+(N:ℂ)/2) (𝓝[≠] (-(N:ℂ)/2)) (𝓝 0) := by
          convert (tendsto_id.mono_left nhdsWithin_le_nhds).add_const ((N:ℂ)/2) using 1 <;> ring
        have hsum := tendsto_finset_sum (Ico 1 m) (fun l hl => (ih l (mem_Ico.mp hl).2).const_mul (w (m-l)))
        have hnum := (hz.mul_const (w m)).add hsum
        have hden : Tendsto (fun s : ℂ => (m:ℂ)*((m:ℂ)+2*s))
            (𝓝[≠] (-(N:ℂ)/2)) (𝓝 ((m:ℂ)*((m:ℂ)-(N:ℂ)))) := by
          have hc : ContinuousAt (fun s : ℂ => (m:ℂ)*((m:ℂ)+2*s)) (-(N:ℂ)/2) := by fun_prop
          convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> ring
        have ht := hnum.div hden hd
        have hr := physical_reflected_residue_recurrence w N m hw hN hm
        rw [zero_mul,zero_add,show (∑ l ∈ Ico 1 m, w (m-l)*coeff ℂ l (physicalReflectedResidueSeries w N)) /
          ((m:ℂ)*((m:ℂ)-(N:ℂ))) = coeff ℂ m (physicalReflectedResidueSeries w N) by
            exact (div_eq_iff hd).mpr (by linear_combination -hr)] at ht
        convert ht using 1
        ext s
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        rw [physical_frobenius_step]
        change (s+(N:ℂ)/2)*
          ((w (n+1)+∑ l ∈ Ico 1 (n+1), w (n+1-l)*physicalFrobeniusCoeff w s l)/
            (((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)+2*s))) =
          ((s+(N:ℂ)/2)*w (n+1)+∑ l ∈ Ico 1 (n+1),
            w (n+1-l)*((s+(N:ℂ)/2)*physicalFrobeniusCoeff w s l))/
            (((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)+2*s))
        rw [←mul_div_assoc]
        congr 1
        rw [mul_add,mul_sum]
        congr 1
        apply sum_congr rfl
        intro l hl
        ring

end RWZ
