import RWZ.LowFrequencyBranchFirstPhysicalStrength
import RWZ.ExteriorParityStrength

namespace RWZ.LowFrequencyBranchFirst.Physical
open Set Filter
open scoped Topology

theorem actual_RW_strength_first (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun ν : ℝ => niaStrengthReal .axial ell ν/ν) (𝓝[>] 0)
      (𝓝 (2*Real.pi*(-1:ℝ)^ell)) := by
  have h := actual_RW_strength_complex_first ell hell
  have hc : 2*(Real.pi:ℂ)*(-1:ℂ)^ell=((2*Real.pi*(-1:ℝ)^ell:ℝ):ℂ) := by push_cast;ring
  rw [hc] at h
  have hr := (Complex.continuous_re.tendsto ((2*Real.pi*(-1:ℝ)^ell:ℝ):ℂ)).comp h
  simpa only [Function.comp_def,←Complex.ofReal_div,Complex.ofReal_re] using hr

/-- Actual physical branch-strength first coefficient for every integer
ell>=2, BOTH RW/Z parities and the literal right-minus-left UP jump.
The final premises are physical parity and ell alone. No desired first
jet, matching, phase, normalization, bound or coefficient is an input. -/
theorem actual_strength_first (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun ν : ℝ => niaStrengthReal p ell ν/ν) (𝓝[>] 0)
      (𝓝 (2*Real.pi*(-1:ℝ)^ell)) := by
  cases p with
  | axial => exact actual_RW_strength_first ell hell
  | polar =>
    let γ := darbouxGamma (multipoleL ell)
    have hγ : 0<γ := special_gamma_positive (multipole_L_bound ell hell)
    have hi : Tendsto (fun ν : ℝ => ν) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hn : Tendsto (fun ν : ℝ => γ-ν) (𝓝[>] 0) (𝓝 γ) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=γ)).sub hi
    have hd : Tendsto (fun ν : ℝ => γ+ν) (𝓝[>] 0) (𝓝 γ) := by
      simpa only [add_zero] using (tendsto_const_nhds (x:=γ)).add hi
    have hf := hn.div hd hγ.ne'
    rw [div_self hγ.ne'] at hf
    have h := hf.mul (actual_RW_strength_first ell hell)
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ν hν
    change ((γ-ν)/(γ+ν))*(niaStrengthReal .axial ell ν/ν)=niaStrengthReal .polar ell ν/ν
    rw [exterior_parity_nia_strength ell hell hν]
    dsimp [γ]
    ring

end RWZ.LowFrequencyBranchFirst.Physical
