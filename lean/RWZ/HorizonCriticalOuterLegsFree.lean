import RWZ.HorizonCriticalOuterLegsRate

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Exact free flow in the same physical normalized state (u,u_X/s).
The two columns are exp(+-i*s*t)(1,+-1), with determinant -2. -/
noncomputable def horizonCriticalOuterLegFree (s : ℂ) (t : ℝ) :
    RadialState →L[ℂ] RadialState :=
  let A := (Complex.exp (Complex.I*s*(t:ℂ))/2) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ)+(ContinuousLinearMap.snd ℂ ℂ ℂ))
  let B := (Complex.exp (-(Complex.I*s)*(t:ℂ))/2) •
    ((ContinuousLinearMap.fst ℂ ℂ ℂ)-(ContinuousLinearMap.snd ℂ ℂ ℂ))
  (A+B).prod (A-B)

theorem horizon_critical_outer_leg_free_actual_ode (s : ℂ) (v : RadialState) (t : ℝ) :
    HasDerivAt (fun u => horizonCriticalOuterLegFree s u v)
      (Complex.I*s*(horizonCriticalOuterLegFree s t v).2,
       Complex.I*s*(horizonCriticalOuterLegFree s t v).1) t := by
  let k := Complex.I*s
  have hp := ((((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul k).cexp).mul_const
    (v.1+v.2)).div_const 2
  have hm := ((((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-k)).cexp).mul_const
    (v.1-v.2)).div_const 2
  convert (hp.add hm).prodMk (hp.sub hm) using 1
  · funext u
    apply Prod.ext <;>
      (simp [horizonCriticalOuterLegFree,k,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring)
  · apply Prod.ext <;>
      (simp [horizonCriticalOuterLegFree,k,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring)

theorem horizon_critical_outer_leg_free_initial (s : ℂ) :
    horizonCriticalOuterLegFree s 0 = ContinuousLinearMap.id ℂ RadialState := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [horizonCriticalOuterLegFree] <;> ring

theorem horizon_critical_outer_leg_free_column (s σ : ℂ) (t : ℝ)
    (hσ : σ=1 ∨ σ=-1) :
    horizonCriticalOuterLegFree s t (1,σ) =
      (Complex.exp ((σ*(Complex.I*s))*(t:ℂ)),
       σ*Complex.exp ((σ*(Complex.I*s))*(t:ℂ))) := by
  rcases hσ with rfl | rfl
  · simp [horizonCriticalOuterLegFree]
  · simp [horizonCriticalOuterLegFree]
    ring

theorem horizon_critical_outer_leg_relative_to_absolute
    {u E : ℂ} {ε H : ℝ} (hE : E ≠ 0)
    (hu : ‖u/E-1‖ ≤ ε) (hH : ‖E‖ ≤ H) : ‖u-E‖ ≤ H*ε := by
  have he : u-E=E*(u/E-1) := by field_simp
  rw [he,norm_mul]
  exact mul_le_mul hH hu (norm_nonneg _) (by linarith [norm_nonneg E])

theorem horizon_critical_outer_legs_actual_column_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s σ : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+1/Real.sqrt R) → (σ=1 ∨ σ=-1) →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.pi-1/Real.sqrt R →
      ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T-
          horizonCriticalOuterLegFree s T) (1,σ)‖ ≤ C/Real.sqrt R := by
  obtain ⟨C,hC,hb⟩ := horizon_critical_outer_legs_actual_sqrt_error p ell hell a ha
  refine ⟨Real.exp (a*Real.pi)*C,by positivity,?_⟩
  intro R α s σ hR hs hα hσ T hT hTlen
  obtain ⟨hR1,_,_,him⟩ := horizon_critical_outer_leg_disk ha hR hs
  have hTπ : T ≤ Real.pi := by
    have hδ := (horizon_critical_outer_leg_gap hR1).2.2.1
    linarith
  have hk : |(σ*(Complex.I*s)).re| ≤ a := by
    rcases hσ with rfl | rfl <;> simpa [Complex.mul_re,abs_neg] using him
  have hphase := ExteriorMatchingEndpoint.free_phase_bound ha hk hT hTπ
  obtain ⟨h1,h2⟩ := hb R α s σ hR hs hα hσ T hT hTlen
  have hr1 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _) h1 hphase
  have hr2 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _) h2 hphase
  have hσ2 : σ*σ=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have he : ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
      σ*Complex.exp ((σ*(Complex.I*s))*(T:ℂ))‖ =
      ‖σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
        Complex.exp ((σ*(Complex.I*s))*(T:ℂ))‖ := by
    have hid : (horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
        σ*Complex.exp ((σ*(Complex.I*s))*(T:ℂ)) =
        σ*(σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))) := by
      rw [mul_sub,←mul_assoc σ σ,hσ2,one_mul]
    rw [hid,norm_mul,hσn,one_mul]
  change max ‖_‖ ‖_‖ ≤ _
  simp only [ContinuousLinearMap.sub_apply,horizon_critical_outer_leg_free_column s σ T hσ,
    Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]
  rw [he]
  exact (max_le hr1 hr2).trans_eq (by ring)

theorem horizon_critical_outer_leg_opnorm_from_columns
    (P : RadialState →L[ℂ] RadialState) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ‖P (1,1)‖ ≤ ε) (hm : ‖P (1,-1)‖ ≤ ε) : ‖P‖ ≤ 2*ε := by
  apply ContinuousLinearMap.opNorm_le_bound P (by positivity)
  intro v
  have hv : v = ((v.1+v.2)/2) • ((1,1):RadialState)+
      ((v.1-v.2)/2) • ((1,-1):RadialState) := by
    apply Prod.ext <;> simp <;> ring
  have hcoef1 : ‖(v.1+v.2)/2‖ ≤ ‖v‖ := by
    rw [norm_div]; norm_num only [Complex.norm_ofNat]
    have hh := (norm_add_le v.1 v.2).trans (add_le_add (norm_fst_le v) (norm_snd_le v))
    linarith
  have hcoef2 : ‖(v.1-v.2)/2‖ ≤ ‖v‖ := by
    rw [norm_div]; norm_num only [Complex.norm_ofNat]
    have hh := (norm_sub_le v.1 v.2).trans (add_le_add (norm_fst_le v) (norm_snd_le v))
    linarith
  calc
    ‖P v‖ = ‖((v.1+v.2)/2) • P (1,1)+((v.1-v.2)/2) • P (1,-1)‖ := by
      conv_lhs => rw [hv]
      rw [map_add,map_smul,map_smul]
    _ ≤ ‖(v.1+v.2)/2‖*‖P (1,1)‖+‖(v.1-v.2)/2‖*‖P (1,-1)‖ := by
      simpa only [norm_smul] using norm_add_le (((v.1+v.2)/2) • P (1,1)) (((v.1-v.2)/2) • P (1,-1))
    _ ≤ ‖v‖*ε+‖v‖*ε := add_le_add
      (mul_le_mul hcoef1 hp (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul hcoef2 hm (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem horizon_critical_outer_legs_actual_operator_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+1/Real.sqrt R) → ∀ T : ℝ,
      0 ≤ T → T ≤ Real.pi-1/Real.sqrt R →
      ‖horizonCriticalOuterLegFlow p ell (1/R) α s T-
          horizonCriticalOuterLegFree s T‖ ≤ C/Real.sqrt R := by
  obtain ⟨C,hC,hb⟩ := horizon_critical_outer_legs_actual_column_error p ell hell a ha
  refine ⟨2*C,by positivity,?_⟩
  intro R α s hR hs hα T hT hTlen
  exact (horizon_critical_outer_leg_opnorm_from_columns _ (by positivity)
    (hb R α s 1 hR hs hα (Or.inl rfl) T hT hTlen)
    (hb R α s (-1) hR hs hα (Or.inr rfl) T hT hTlen)).trans_eq (by ring)

end RWZ
