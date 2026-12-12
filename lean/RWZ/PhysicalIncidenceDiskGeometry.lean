import RWZ.PhysicalIncidenceControls
import RWZ.HorizonDiskBoundsInstances
import RWZ.ExteriorCollarFamily

namespace RWZ.PhysicalIncidenceDisk
open Set Filter Metric GreenKernel
open scoped Topology

noncomputable def scale (n : ℕ) (a : ℝ) : ℝ := (n:ℝ)/2+a
noncomputable def width (B r : ℝ) : ℝ := B+r+1
noncomputable def height : ℝ := ExteriorCollar.farHeight+1

theorem width_positive {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) : 0 < width B r := by
  unfold width
  linarith

theorem height_valid : ExteriorCollar.farHeight < height := by unfold height; linarith

theorem cell_control {a r : ℝ} (hr : 0 ≤ r)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) : 0 ≤ a ∧ r ≤ 1 := by
  constructor <;> linarith

theorem center_offset (n : ℕ) (a b : ℝ) :
    horizonDiskCenter n a b+(scale n a:ℂ) = Complex.I*(b:ℂ) := by
  unfold horizonDiskCenter scale
  push_cast
  ring

/-- The whole shifted disk, including its boundary, lies inside one fixed
larger collar frequency disk. The imaginary center shift is included. -/
theorem disk_subset_collar {n : ℕ} {a b r B : ℝ} (hb : |b| ≤ B) :
    closedBall (horizonDiskCenter n a b) r ⊆ closedBall (-(scale n a:ℂ)) (width B r) := by
  intro s hs
  have hc : dist (horizonDiskCenter n a b) (-(scale n a:ℂ)) = |b| := by
    rw [dist_eq_norm,sub_neg_eq_add,center_offset]
    simp
  apply mem_closedBall.mpr
  have ht := dist_triangle s (horizonDiskCenter n a b) (-(scale n a:ℂ))
  have hd := mem_closedBall.mp hs
  rw [hc] at ht
  dsimp [width]
  linarith

/-- Reuse the ACTUAL collar condition R>=8*(w+1), with an automatically
constructed integer cutoff. No frequency-dependent tilt/anchor is used. -/
theorem collar_cutoff {a r B : ℝ} (ha : 0 ≤ a) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → 8*(width B r+1) ≤ scale n a := by
  obtain ⟨N0,hN⟩ := exists_nat_gt (16*(width B r+1))
  refine ⟨N0,?_⟩
  intro n hn
  have hnn : (N0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  unfold scale
  linarith

theorem scale_positive {n : ℕ} {a B r : ℝ} (hw : 0 < width B r)
    (hR : 8*(width B r+1) ≤ scale n a) : 0 < scale n a := by linarith

theorem fixed_anchor_exponent {n : ℕ} {a B r : ℝ} (hr : 0 ≤ r)
    (hB : 0 ≤ B) (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16)
    (hR : 8*(width B r+1) ≤ scale n a) :
    ((n:ℝ)/2+a+r)*|1/scale n a| ≤ 2 := by
  have hw := width_positive hB hr
  have hRp := scale_positive hw hR
  have hR1 : 1 ≤ scale n a := by linarith
  have hr1 := (cell_control hr ha ha').2
  change (scale n a+r)*|1/scale n a| ≤ 2
  rw [abs_of_pos (one_div_pos.mpr hRp),mul_one_div]
  apply (div_le_iff₀ hRp).mpr
  linarith

/-- The spatial anchor is a constant complex-valued function of s. -/
theorem anchor_parameter_derivative (n : ℕ) (a : ℝ) (s : ℂ) :
    HasDerivAt (fun _ : ℂ => ((1/scale n a:ℝ):ℂ)) 0 s := hasDerivAt_const s _

theorem tilt_parameter_derivative (n : ℕ) (a B r : ℝ) (s : ℂ) :
    HasDerivAt (fun _ : ℂ => (ExteriorCollar.collarTilt (width B r) (scale n a):ℂ)) 0 s :=
  hasDerivAt_const s _

end RWZ.PhysicalIncidenceDisk

#print axioms RWZ.PhysicalIncidenceDisk.disk_subset_collar
#print axioms RWZ.PhysicalIncidenceDisk.fixed_anchor_exponent
