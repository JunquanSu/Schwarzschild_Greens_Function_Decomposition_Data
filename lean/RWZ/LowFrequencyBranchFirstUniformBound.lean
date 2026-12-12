import RWZ.LowFrequencyBranchFirstUniformNorm

namespace RWZ.LowFrequencyBranchFirst.Uniform
open Set Filter MeasureTheory
open scoped Topology

noncomputable def renormalizedForcing (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  Matched.actualForcing ell ν A σ t/(-(ν:ℂ))+(Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I

/-- Uniform domination of the actual NONZERO-frequency renormalized
forcing on the complete positive spatial ray. The shared pointwise
limit alone does not imply this result. All Taylor, kernel, state,
spatial and logarithmic estimates are discharged internally. -/
theorem actual_renormalized_forcing_log_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ t : ℝ,0≤t →
      ‖renormalizedForcing ell ν A σ t‖≤M*(1+Real.log (1+t)) := by
  obtain ⟨r,D,hr,hD,herror⟩ := actual_near_divided_error_bound ell hell hA hσ
  let c := r/2
  have hc : 0<c := by dsimp [c];positivity
  obtain ⟨J,hJ,hfirst⟩ := actual_finite_first_regular_bound ell hell hA hσ
  obtain ⟨C,hC,htails⟩ := actual_density_uniform_tails ell hell hA hσ
  obtain ⟨K,hK,hcutlog⟩ := actual_cutoff_log_bound hA hσ hc
  obtain ⟨L,hL,hlog⟩ := actual_ray_log_growth hA hσ
  let B := D*c+J+2*C/c+K+Real.pi
  let M := B+L+|Real.log c|+1
  have hB : 0≤B := by dsimp [B];positivity
  have hM : 0<M := by dsimp [M];positivity
  have hMnear : B+L≤M := by dsimp [M];linarith [abs_nonneg (Real.log c)]
  have hMlarge : 2*C/c+|Real.log c|+Real.pi+1≤M := by
    dsimp [M,B]
    nlinarith [mul_pos hD hc]
  have hsmall : ∀ᶠ ν : ℝ in 𝓝[>] 0,ν≤min 1 c :=
    (eventually_le_nhds (lt_min zero_lt_one hc)).filter_mono nhdsWithin_le_nhds
  refine ⟨M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin,hsmall,htails,
    actual_forcing_split ell hell hA hσ,actual_finite_difference_identity ell hell hA hσ] with ν hν hνsmall htail hsplit hidentity
  change 0<ν at hν
  have hν1 : ν≤1 := hνsmall.trans (min_le_left _ _)
  have hνc : ν≤c := hνsmall.trans (min_le_right _ _)
  let T := c/ν
  have hT : 0<T := div_pos hc hν
  have hm : ν*T=c := mul_div_cancel₀ c hν.ne'
  have hνT : ν*(1+T)≤r := by
    have hrc : 2*c=r := by dsimp [c];ring
    nlinarith
  have hs : (-(ν:ℂ))≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  intro t ht
  have hx : 0≤Real.log (1+t) := Real.log_nonneg (by linarith)
  by_cases htT : t≤T
  · let e := ∫ u in t..T,Near.error ell ν A σ t u
    let d := finiteFirst ell A σ t T
    let x := ∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell ν A σ t u
    let y := ∫ u : ℝ in Ioi T,Forcing.zeroProfileDensity ell 0 A σ t u
    let a := Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ T))
    let b := Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
    let phase := ((σ*Real.pi:ℝ):ℂ)*Complex.I
    have hE : ‖e/(-(ν:ℂ))‖≤D*c := by
      have he := herror ν t T hν ht htT hνT
      exact he.trans ((mul_le_mul_of_nonneg_left (sub_le_self T ht) (by positivity : 0≤D*ν)).trans_eq
        (by calc D*ν*T=D*(ν*T) := by ring
                 _=D*c := by rw [hm]))
    have hJb : ‖d-a+b‖≤J := hfirst t T ht htT
    have hfar : ‖(x-y)/(-(ν:ℂ))‖≤2*C/c :=
      divided_tail_difference_bound hν hc hC.le (by rfl : c/ν≤T)
        (htail t T ht htT).1.2 (htail t T ht htT).2.2
    have hKb : ‖(Real.log ν:ℂ)+a‖≤K := hcutlog ν hν hν1
    have hLb : ‖b‖≤L*(1+Real.log (1+t)) := hlog t ht
    have heq : renormalizedForcing ell ν A σ t=
        e/(-(ν:ℂ))+(d-a+b)+(x-y)/(-(ν:ℂ))+((Real.log ν:ℂ)+a)-b-phase :=
      first_difference_algebra _ _ _ _ _ _ _ _ _ _ _ hs (hsplit t T ht htT) (hidentity t T htT)
    calc
      _ ≤ ‖e/(-(ν:ℂ))‖+‖d-a+b‖+‖(x-y)/(-(ν:ℂ))‖+‖(Real.log ν:ℂ)+a‖+‖b‖+‖phase‖ := by
        rw [heq]
        exact norm_six_terms _ _ _ _ _ _
      _ ≤ D*c+J+2*C/c+K+L*(1+Real.log (1+t))+Real.pi :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hE hJb) hfar) hKb) hLb)
          (le_of_eq (physical_phase_norm hσ))
      _ = B+L*(1+Real.log (1+t)) := by dsimp [B];ring
      _ ≤ (B+L)*(1+Real.log (1+t)) := constant_plus_weight hB hx
      _ ≤ _ := mul_le_mul_of_nonneg_right hMnear (by linarith)
  · have hTt : T≤t := le_of_not_ge htT
    have hF : ‖Matched.actualForcing ell ν A σ t/(-(ν:ℂ))‖≤2*C/c := by
      unfold Matched.actualForcing
      exact divided_tail_difference_bound hν hc hC.le hTt
        (htail t t ht le_rfl).1.2 (htail t t ht le_rfl).2.2
    have hνlog := frequency_log_large_start hν hν1 hc hTt
    have hnorm : ‖renormalizedForcing ell ν A σ t‖≤2*C/c+Real.log (1+t)+|Real.log c|+Real.pi := by
      unfold renormalizedForcing
      have h := (norm_sub_le (Matched.actualForcing ell ν A σ t/(-(ν:ℂ))+(Real.log ν:ℂ))
        (((σ*Real.pi:ℝ):ℂ)*Complex.I)).trans
          (add_le_add_right (norm_add_le _ _) _)
      rw [Complex.norm_real,Real.norm_eq_abs,physical_phase_norm hσ] at h
      exact h.trans ((add_le_add (add_le_add hF hνlog) le_rfl).trans_eq (by ring))
    calc
      _ ≤ 2*C/c+Real.log (1+t)+|Real.log c|+Real.pi := hnorm
      _ ≤ (2*C/c+|Real.log c|+Real.pi)+(1+Real.log (1+t)) := by linarith
      _ ≤ (2*C/c+|Real.log c|+Real.pi+1)*(1+Real.log (1+t)) :=
        by simpa only [one_mul] using
          (constant_plus_weight (a:=2*C/c+|Real.log c|+Real.pi) (b:=1) (by positivity) hx)
      _ ≤ _ := mul_le_mul_of_nonneg_right hMlarge (by linarith)

/-- The actual raw half-line operator clamps negative spatial arguments
at zero. This supplies the all-real logarithmic weight needed by its
constructed inverse without inventing a negative-ray physical match. -/
theorem actual_clamped_forcing_log_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,∀ u : ℝ,
      ‖renormalizedForcing ell ν A σ (max u 0)‖≤M*(1+Real.log (1+|u|)) := by
  obtain ⟨M,hM,hbound⟩ := actual_renormalized_forcing_log_bound ell hell hA hσ
  refine ⟨M,hM,hbound.mono (fun ν hν u => ?_)⟩
  have hh := hν (max u 0) (le_max_right _ _)
  have hm : max u 0≤|u| := max_le (le_abs_self u) (abs_nonneg u)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (Real.log_le_log (by positivity : (0:ℝ)<1+max u 0) (by linarith)) 1) hM.le)

end RWZ.LowFrequencyBranchFirst.Uniform
