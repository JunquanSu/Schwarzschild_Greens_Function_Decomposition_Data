import RWZ.LowFrequencyAmplitudeBank
import RWZ.ContinuedUPFrequency
import RWZ.ASFrequencyIndentationGeometry

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_bank_arc_k_jacobian (σ r θ : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.I*ASFrequencyIndentation.radial σ r u)
      (Complex.I*ASFrequencyIndentation.tangent σ r θ) θ := by
  simpa only [ASFrequencyIndentation.point,zero_add] using
    (ASFrequencyIndentation.point_hasDerivAt 0 σ r θ).const_mul Complex.I

theorem low_frequency_amplitude_bank_arc_fourier (σ r θ T : ℝ) :
    Complex.exp (-Complex.I*(Complex.I*ASFrequencyIndentation.radial σ r θ)*(T:ℂ))=
      Complex.exp (ASFrequencyIndentation.radial σ r θ*(T:ℂ)) := by
  congr 1
  calc
    _ = -(Complex.I*Complex.I)*(ASFrequencyIndentation.radial σ r θ*(T:ℂ)) := by ring
    _ = _ := by simp

/-- A derived pole-free bounded physical window over EVERY bank angle.
The radius is an output, not a prescribed small-frequency assumption. -/
theorem low_frequency_amplitude_bank_actual_green_window (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    ∃ ε : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ ∀ s : ℂ, s≠0 → ‖s‖≤ε → 0≤(damping s σ).re →
      ContinuedUP.fullW p ell hell σ s≠0 ∧
        ‖ContinuedUP.green p ell hell σ s X Y‖≤‖staticInfinityGreen p ell hell X Y‖+1 := by
  have he := (low_frequency_amplitude_bank_actual_fullW_eventually_ne_zero p ell hell hσ).and
    (low_frequency_amplitude_bank_actual_green_bound p ell hell hσ X Y)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  let ε := min r (1/4:ℝ)/2
  have hmin : 0<min r (1/4:ℝ) := lt_min hr (by norm_num)
  have hε : 0<ε := half_pos hmin
  have hεr : ε<r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hεq : ε<(1/4:ℝ) := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨ε,hε,hεq,fun s hs hn hd => ?_⟩
  apply hb
  exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hn.trans_lt hεr,hs,hd⟩

theorem low_frequency_amplitude_bank_arc_closed {σ r θ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (hθ : θ∈Icc 0 Real.pi) :
    ASFrequencyIndentation.radial σ r θ ∈ closedRayDamping σ := by
  have hs := Real.sin_nonneg_of_mem_Icc hθ
  refine ⟨?_,ASFrequencyIndentation.radial_ne_zero σ θ hr.ne'⟩
  rcases hσ with rfl|rfl <;>
    simp [ASFrequencyIndentation.radial,damping,speed,Complex.mul_re,Complex.mul_im,Complex.exp_im] <;>
      nlinarith [mul_nonneg hr.le hs]

theorem low_frequency_amplitude_bank_green_continuousWithinAt (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) {z : ℂ}
    (hz : z∈closedRayDamping σ) (hn : ‖z‖<(1/4:ℝ)) (hW : ContinuedUP.fullW p ell hell σ z≠0) :
    ContinuousWithinAt (fun w => ContinuedUP.green p ell hell σ w X Y) (closedRayDamping σ) z := by
  have hH (V : ℝ) : ContinuousAt (fun w : ℂ =>
      ((ContinuedUP.incoming p ell hell w).value V,deriv (ContinuedUP.incoming p ell hell w).value V)) z := by
    have hh := low_frequency_actual_horizon_rows_analytic (staticInfinityExpansion p ell hell) V z hn
    change AnalyticAt ℂ (fun w => (ContinuedUP.incoming p ell hell w).value V) z ∧
      AnalyticAt ℂ (fun w => deriv (ContinuedUP.incoming p ell hell w).value V) z at hh
    exact hh.1.continuousAt.prodMk hh.2.continuousAt
  have hu (V : ℝ) := ContinuedUP.state_closed_continuous p ell hell hσ V z hz
  have hw : ContinuousWithinAt (fun w => ContinuedUP.fullW p ell hell σ w) (closedRayDamping σ) z := by
    have he : (fun w => ContinuedUP.fullW p ell hell σ w)=fun w =>
        (ContinuedUP.incoming p ell hell w).value 1*(ContinuedUP.state p ell σ w 1).2-
          (ContinuedUP.state p ell σ w 1).1*deriv (ContinuedUP.incoming p ell hell w).value 1 := by
      funext w
      rw [ContinuedUP.fullW_at p ell hell σ w 1]
      rfl
    rw [he]
    exact ((hH 1).fst.continuousWithinAt.mul (hu 1).snd).sub
      ((hu 1).fst.mul (hH 1).snd.continuousWithinAt)
  exact ((hH (min X Y)).fst.continuousWithinAt.mul (hu (max X Y)).fst).div hw hW

end RWZ
