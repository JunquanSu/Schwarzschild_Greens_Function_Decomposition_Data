import RWZ.NonASStripIncidenceDomain
import RWZ.OriginRadialLog

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex OriginRadialLog
open scoped Topology

def halfDisk (δ : ℝ) (upper : Bool) : Set ℂ := Metric.ball 0 δ ∩ NegativeRadialCharts.domain upper

theorem half_disk_open (δ : ℝ) (upper : Bool) : IsOpen (halfDisk δ upper) :=
  isOpen_ball.inter (NegativeRadialCharts.domain_open upper)

theorem half_disk_convex (δ : ℝ) (upper : Bool) : Convex ℝ (halfDisk δ upper) :=
  (convex_ball (0:ℂ) δ).inter (NegativeRadialCharts.domain_convex upper)

noncomputable def localPoint (δ : ℝ) (upper : Bool) : ℂ :=
  ((-δ/4:ℝ):ℂ)+((NegativeRadialCharts.sign upper*δ/4:ℝ):ℂ)*Complex.I

theorem local_point_left {δ : ℝ} (hδ : 0<δ) (upper : Bool) : (localPoint δ upper).re<0 := by
  simp only [localPoint,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_self,add_zero]
  linarith

theorem local_point_mem {δ : ℝ} (hδ : 0<δ) (upper : Bool) : localPoint δ upper∈halfDisk δ upper := by
  constructor
  · apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    cases upper <;> simp only [localPoint,NegativeRadialCharts.sign,Bool.false_eq_true,if_false,if_true,
      add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_self,add_zero,add_im,
      mul_im,mul_one,zero_add]
    all_goals rw [abs_of_neg (by linarith : -δ/4<0)]
    · rw [abs_of_neg (by linarith : -1*δ/4<0)];linarith
    · rw [abs_of_pos (by linarith : 1*δ/4>0)];linarith
  · cases upper <;> simp [localPoint,NegativeRadialCharts.sign,NegativeRadialCharts.domain] <;> linarith

theorem half_disk_slit {δ : ℝ} {upper : Bool} {r : ℂ} (hr : r∈halfDisk δ upper) :
    r∈slitDomain δ := by
  refine ⟨hr.1,Complex.mem_slitPlane_iff.mpr (Or.inr ?_)⟩
  cases upper
  · exact ne_of_lt (show r.im<0 from hr.2)
  · exact ne_of_gt (show 0<r.im from hr.2)

/-- Analytic continuation from the actual overlap with the negative radial
field to a whole small chosen half-disk. -/
theorem analytic_eq_half_disk_of_left {δ : ℝ} (hδ : 0<δ) (upper : Bool) {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (halfDisk δ upper)) (hg : AnalyticOnNhd ℂ g (halfDisk δ upper))
    (he : ∀r∈halfDisk δ upper,r.re<0→f r=g r) : EqOn f g (halfDisk δ upper) := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (half_disk_convex δ upper).isPreconnected
    (local_point_mem hδ upper)
  have hm : localPoint δ upper∈(halfDisk δ upper)∩{r : ℂ | r.re<0} :=
    ⟨local_point_mem hδ upper,local_point_left hδ upper⟩
  filter_upwards [((half_disk_open δ upper).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds hm] with r hr
  exact he r hr.1 hr.2

noncomputable def localBranch (L : ℝ) (N : ℕ) (upper : Bool) : ℂ→ℂ :=
  if upper then upperPrimitive L (nu N) else lowerPrimitive L (nu N)
noncomputable def modelValue (L : ℝ) (N : ℕ) (upper : Bool) (a b r : ℂ) : ℂ :=
  a*originRegularPhysical L (nu N) r+b*basisValue L (nu N) (localBranch L N upper) r
noncomputable def modelFirst (L : ℝ) (N : ℕ) (upper : Bool) (a b r : ℂ) : ℂ :=
  a*originRegularXState L (nu N) r+b*basisFirst L (nu N) (localBranch L N upper) r

theorem actual_local_branch_overlap (L : ℝ) (N : ℕ) {upper : Bool} {r : ℂ}
    (hr : r∈NegativeRadialCharts.domain upper) :
    basisValue L (nu N) (negativePrimitive L (nu N)) r=basisValue L (nu N) (localBranch L N upper) r ∧
    basisFirst L (nu N) (negativePrimitive L (nu N)) r=basisFirst L (nu N) (localBranch L N upper) r := by
  cases upper
  · exact actual_lower_overlap_rows L (nu N) hr
  · exact actual_upper_overlap_rows L (nu N) hr

end RWZ.NonASStripIncidence
