import RWZ.ReflectedLowerContoursIdentity
import RWZ.GeneralASWalkEvaluationKernelFiniteParts

/-! Bank-filtered source-residue instruments. The physical reflected
function is always the existing coefficient-defined leftKernel. -/
namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

theorem weighted_of_finite_limit {f : ℂ → ℂ} {z v : ℂ} {l : Filter ℂ}
    (ht : Tendsto (fun s : ℂ => s) l (𝓝 z)) (hf : Tendsto f l (𝓝 v)) :
    Tendsto (fun s : ℂ => (s-z)*f s) l (𝓝 0) := by
  have hz : Tendsto (fun s : ℂ => s-z) l (𝓝 0) := by simpa using ht.sub_const z
  simpa only [zero_mul] using hz.mul hf

theorem real_bank_nontrivial (σ x : ℝ) (hσ : σ=1 ∨ σ= -1) :
    NeBot (𝓝[rayDampingDomain σ] (x:ℂ)) :=
  ContinuedUP.boundary_filter_nontrivial hσ (by simp [damping,speed,Complex.mul_re])

theorem real_bank_le_punctured (σ x : ℝ) :
    𝓝[rayDampingDomain σ] (x:ℂ) ≤ 𝓝[≠] (x:ℂ) := by
  apply nhdsWithin_mono
  intro s hs he
  subst s
  simp [rayDampingDomain,damping,speed,Complex.mul_re] at hs

theorem left_eventually_eq_difference (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {z : ℂ} (hz : z.re<0)
    (hw : ∀ᶠ s in 𝓝[rayDampingDomain σ] z, ContinuedUP.fullW p ell hell σ s≠0)
    (X Y : ℝ) :
    (fun s => ReflectedLowerContours.leftKernel p ell hell σ s X Y) =ᶠ[𝓝[rayDampingDomain σ] z]
      (fun s => ContinuedUP.green p ell hell σ s X Y-
        horizonDirectSplit (horizonArcExpansion p ell hell) s X Y) := by
  have hn : ∀ᶠ s in 𝓝[rayDampingDomain σ] z, s.re<0 :=
    nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz)
  filter_upwards [hw,hn,self_mem_nhdsWithin] with s hW hneg hs
  have hs0 : s≠0 := by intro he; simp [he] at hneg
  have hm := (positive_parameter_nonresonant (-s) (by simpa using neg_pos.mpr hneg)).2
  exact ReflectedLowerContours.left_eq_full_sub_direct p ell hell σ hs0
    (full_kernel_bank_nonresonant hs) hm hW X Y

theorem reflected_weighted_of_limits (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {z rf rd : ℂ} (hz : z.re<0)
    (hw : ∀ᶠ s in 𝓝[rayDampingDomain σ] z, ContinuedUP.fullW p ell hell σ s≠0)
    (X Y : ℝ)
    (hf : Tendsto (fun s : ℂ => (s-z)*ContinuedUP.green p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] z) (𝓝 rf))
    (hd : Tendsto (fun s : ℂ => (s-z)*horizonDirectSplit (horizonArcExpansion p ell hell) s X Y)
      (𝓝[rayDampingDomain σ] z) (𝓝 rd)) :
    Tendsto (fun s : ℂ => (s-z)*ReflectedLowerContours.leftKernel p ell hell σ s X Y)
      (𝓝[rayDampingDomain σ] z) (𝓝 (rf-rd)) := by
  apply (hf.sub hd).congr'
  filter_upwards [left_eventually_eq_difference p ell hell σ hz hw X Y] with s hs
  rw [hs]
  ring

end RWZ.HorizonSplitASConsumer
