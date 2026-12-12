import RWZ.HorizonCriticalOuterLegsFree

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Actual fixed-gap outer legs. True partial mass is O(1/R) on each
leg; BOTH unit rows are derived from the same actual ordered flow. -/
theorem horizon_fixed_outer_unit_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0<δ) (hδπ : δ≤Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s σ : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+δ) → (σ=1 ∨ σ=-1) →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.pi-δ →
      ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).1/
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))-1‖ ≤ C/R ∧
      ‖σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2/
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))-1‖ ≤ C/R := by
  obtain ⟨K,hK,hm⟩ := horizon_critical_outer_leg_shifted_mass p ell hell
  let M := 2*Real.exp (2*a*Real.pi+2*K/δ)+1
  let J := (1+Real.exp (2*a*Real.pi))*(Real.exp (a*Real.pi)*M/2)
  refine ⟨J*(2*K/δ),by dsimp [J,M]; positivity,?_⟩
  intro R α s σ hR hs hα hσ T hT hTlen
  obtain ⟨hR1,hn,_,him⟩ := horizon_critical_outer_leg_disk ha hR hs
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have hh : 0<1/R := one_div_pos.mpr hRp
  have hh1 : 1/R≤1 := (div_le_one hRp).mpr hR1
  have hmassR (u : ℝ) (hu : 0≤u) (huT : u≤Real.pi-δ) :
      (∫t in (0:ℝ)..u,‖horizonCriticalOuterLegWeight p ell (1/R) α s t‖)≤(2*K/δ)/R := by
    have hbase := hm (1/R) δ α s hh hh1 hδ hδπ hα u hu huT
    have hp := mul_le_mul_of_nonneg_right hn hδ.le
    exact hbase.trans ((div_le_div_of_nonneg_left hK.le (by positivity : 0<(R/2)*δ) hp).trans_eq (by field_simp;ring))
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
  have hTπ : T≤Real.pi := by linarith only [hTlen,hδ]
  have hw_norm (t : ℝ) : ‖w t‖ = ‖horizonCriticalOuterLegWeight p ell (1/R) α s t‖ := by
    simp only [w,norm_mul,hσn,one_mul]
  have hmass (u : ℝ) (hu : u ∈ Icc 0 T) : (∫t in (0:ℝ)..u,‖w t‖)≤2*K/δ := by
    simp_rw [hw_norm]
    exact (hmassR u hu.1 (hu.2.trans hTlen)).trans (div_le_self (by positivity) hR1)
  have hv := horizon_critical_outer_leg_unit_variation hw hq hr hq0 hr0 ha hk hT hTπ hmass
  have hcost : J*(∫ t in (0:ℝ)..T, ‖w t‖) ≤ J*(2*K/δ)/R := by
    simp_rw [hw_norm]
    exact (mul_le_mul_of_nonneg_left (hmassR T hT hTlen)
      (by dsimp [J,M]; positivity)).trans_eq (by ring)
  exact ⟨hv.1.trans hcost,hv.2.trans hcost⟩

end RWZ.QNMFirstCorrection
