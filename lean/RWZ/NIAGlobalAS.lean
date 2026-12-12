import RWZ.NIAGlobalSideIdentity

namespace RWZ.NIAGlobal
open Set Filter Complex ExteriorJost
open scoped Topology

/-- The full jump has a removable AS singularity although each actual
polar bank has a genuine common simple pole. Its residue is NOT removed
from the closed contour. -/
noncomputable def asJump (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ→ℂ :=
  Parity.rec (motive:=fun _=>ℂ→ℂ)
    (fun s=>waeRWGerm ell 1 X Y s-waeRWGerm ell (-1) X Y s)
    (fun s=>dslope (waePolarNumerator ell 1 X Y) (waeAS ell) s-
      dslope (waePolarNumerator ell (-1) X Y) (waeAS ell) s) p

theorem analytic_dslope {f : ℂ→ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨q,hq⟩ := hf
  exact ⟨q.fslope,hq.has_fpower_series_dslope_fslope⟩

theorem actual_AS_jump_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    AnalyticAt ℂ (asJump p ell X Y) (waeAS ell) := by
  cases p
  · exact (wae_rw_germ_analytic ell hell (Or.inl rfl) X Y).sub
      (wae_rw_germ_analytic ell hell (Or.inr rfl) X Y)
  · exact (analytic_dslope (wae_polar_numerator_analytic ell hell (Or.inl rfl) X Y)).sub
      (analytic_dslope (wae_polar_numerator_analytic ell hell (Or.inr rfl) X Y))

theorem actual_AS_jump_extension (p : Parity) (ell : ℕ) (hell : 2≤ell) (X Y : ℝ) :
    asJump p ell X Y =ᶠ[𝓝[≠] (waeAS ell)]
      (fun s=>FrequencyContourMeromorphic.germGreen p ell hell 1 s X Y-
        FrequencyContourMeromorphic.germGreen p ell hell (-1) s X Y) := by
  cases p
  · exact ((actual_RW_AS_germ_eq ell hell (Or.inl rfl) X Y).sub
      (actual_RW_AS_germ_eq ell hell (Or.inr rfl) X Y)).symm
  · filter_upwards [actual_Z_AS_scaled_germ_eq ell hell (Or.inl rfl) X Y,
      actual_Z_AS_scaled_germ_eq ell hell (Or.inr rfl) X Y,self_mem_nhdsWithin] with s hp hm hs
    have hn : s≠waeAS ell := hs
    change dslope _ _ s-dslope _ _ s=_
    rw [dslope_of_ne _ hn,dslope_of_ne _ hn,slope_def_field,slope_def_field,
      wae_polar_numerator_at_AS ell hell (Or.inl rfl) X Y,
      wae_polar_numerator_at_AS ell hell (Or.inr rfl) X Y,←hp,←hm]
    field_simp [sub_ne_zero.mpr hn]
    <;> ring

end RWZ.NIAGlobal
