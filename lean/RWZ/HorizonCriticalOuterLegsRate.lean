import RWZ.HorizonCriticalOuterLegsVariation

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Actual two independent free-mode columns, both normalized state rows,
on either actual periodic outer leg and the entire fixed frequency disk.
Every partial mass and state estimate is discharged in this theorem. -/
theorem horizon_critical_outer_legs_actual_sqrt_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s σ : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+1/Real.sqrt R) → (σ=1 ∨ σ=-1) →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.pi-1/Real.sqrt R →
      ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).1/
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))-1‖ ≤ C/Real.sqrt R ∧
      ‖σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2/
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))-1‖ ≤ C/Real.sqrt R := by
  obtain ⟨K,hK,hm⟩ := horizon_critical_outer_legs_actual_disk_mass p ell hell
  let M := 2*Real.exp (2*a*Real.pi+2*K)+1
  let J := (1+Real.exp (2*a*Real.pi))*(Real.exp (a*Real.pi)*M/2)
  refine ⟨J*(2*K),by dsimp [J,M]; positivity,?_⟩
  intro R α s σ hR hs hα hσ T hT hTlen
  obtain ⟨hR1,_,_,him⟩ := horizon_critical_outer_leg_disk ha hR hs
  obtain ⟨hh,_,_,_,_⟩ := horizon_critical_outer_leg_gap hR1
  let F := horizonCriticalOuterLegFlow p ell (1/R) α s
  let q := fun t => (F t (1,σ)).1
  let r := fun t => σ*(F t (1,σ)).2
  let w := fun t => σ*horizonCriticalOuterLegWeight p ell (1/R) α s t
  let k := σ*(Complex.I*s)
  have hσ2 : σ*σ=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hw : Continuous w := continuous_const.mul
    (horizon_critical_outer_leg_weight_continuous p ell hell hh α s)
  have hq (t : ℝ) : HasDerivAt q (k*r t) t := by
    have hd : HasDerivAt q ((Complex.I*s)*(F t (1,σ)).2) t :=
      (horizon_critical_outer_leg_actual_ode p ell hell hh α s (1,σ) t).fst
    convert hd using 1
    dsimp [k,r,F]
    calc
      σ*(Complex.I*s)*(σ*(horizonCriticalOuterLegFlow p ell (1/R) α s t (1,σ)).2) =
          (σ*σ)*((Complex.I*s)*(horizonCriticalOuterLegFlow p ell (1/R) α s t (1,σ)).2) := by ring
      _ = _ := by rw [hσ2,one_mul]
  have hr (t : ℝ) : HasDerivAt r (k*q t+w t*q t) t := by
    have hd : HasDerivAt (fun u => (F u (1,σ)).2)
        ((Complex.I*s)*(F t (1,σ)).1+
          horizonCriticalOuterLegWeight p ell (1/R) α s t*(F t (1,σ)).1) t :=
      (horizon_critical_outer_leg_actual_ode p ell hell hh α s (1,σ) t).snd
    convert hd.const_mul σ using 1
    dsimp [k,q,w,F]
    ring
  have hq0 : q 0=1 := by simp [q,F,horizon_critical_outer_leg_initial]
  have hr0 : r 0=1 := by simp only [r,F,horizon_critical_outer_leg_initial,ContinuousLinearMap.id_apply]; exact hσ2
  have hk : |k.re| ≤ a := by
    rcases hσ with rfl | rfl <;> simpa [k,Complex.mul_re,abs_neg] using him
  have hTπ : T ≤ Real.pi := by
    have hδ := (horizon_critical_outer_leg_gap hR1).2.2.1
    linarith
  have hw_norm (t : ℝ) : ‖w t‖ = ‖horizonCriticalOuterLegWeight p ell (1/R) α s t‖ := by
    simp only [w,norm_mul,hσn,one_mul]
  have hsqrt : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR1
  have hmass (u : ℝ) (hu : u ∈ Icc 0 T) : (∫ t in (0:ℝ)..u, ‖w t‖) ≤ 2*K := by
    simp_rw [hw_norm]
    exact (hm a R α s ha hR hs hα u hu.1 (hu.2.trans hTlen)).trans
      ((div_le_self (by positivity : 0 ≤ 2*K) hsqrt))
  have hv := horizon_critical_outer_leg_unit_variation hw hq hr hq0 hr0 ha hk hT hTπ hmass
  have hcost : J*(∫ t in (0:ℝ)..T, ‖w t‖) ≤ J*(2*K)/Real.sqrt R := by
    simp_rw [hw_norm]
    exact (mul_le_mul_of_nonneg_left (hm a R α s ha hR hs hα T hT hTlen)
      (by dsimp [J,M]; positivity)).trans_eq (by ring)
  exact ⟨hv.1.trans hcost,hv.2.trans hcost⟩

end RWZ
