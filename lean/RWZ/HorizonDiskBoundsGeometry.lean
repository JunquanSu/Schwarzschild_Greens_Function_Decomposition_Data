import RWZ.HorizonDiskBoundsGap

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonDiskCenter (n : ℕ) (a b : ℝ) : ℂ :=
  (-((n:ℝ)/2+a):ℝ)+Complex.I*(b:ℂ)

/-- A closed frequency disk gives explicit real-cell and imaginary-strip
bounds. Both inequalities hold on its boundary as well as its interior. -/
theorem horizon_disk_bounds_disk_geometry (n : ℕ) (a b r B : ℝ)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) (hb : |b| ≤ B)
    (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n a b) r) :
    ∃ x : ℝ, (1/16:ℝ) ≤ x ∧ x ≤ 7/16 ∧
      s.re = -((n:ℝ)/2+x) ∧ |s.im| ≤ B+r ∧ s.re < 0 ∧
      (n:ℝ)/2+1/16 ≤ ‖s‖ := by
  have hn : ‖s-horizonDiskCenter n a b‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hs
  have hre := (Complex.abs_re_le_norm (s-horizonDiskCenter n a b)).trans hn
  have him := (Complex.abs_im_le_norm (s-horizonDiskCenter n a b)).trans hn
  have hr : (s-horizonDiskCenter n a b).re = s.re+((n:ℝ)/2+a) := by simp [horizonDiskCenter]; ring
  have hi : (s-horizonDiskCenter n a b).im = s.im-b := by simp [horizonDiskCenter]
  rw [hr] at hre
  rw [hi] at him
  let x := -s.re-(n:ℝ)/2
  have hx : (1/16:ℝ) ≤ x := by dsimp [x]; linarith [(abs_le.mp hre).2]
  have hx' : x ≤ 7/16 := by dsimp [x]; linarith [(abs_le.mp hre).1]
  have he : s.re = -((n:ℝ)/2+x) := by dsimp [x]; ring
  have hbn : |s.im| ≤ B+r := by
    have hh := abs_add_le (s.im-b) b
    rw [sub_add_cancel] at hh
    linarith
  have hneg : s.re < 0 := by rw [he]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hsize : (n:ℝ)/2+1/16 ≤ ‖s‖ := by
    have hh := Complex.abs_re_le_norm s
    rw [abs_of_neg hneg] at hh
    rw [he] at hh
    linarith
  exact ⟨x,hx,hx',he,hbn,hneg,hsize⟩

theorem horizon_disk_bounds_disk_clearance (n : ℕ) (a b r B : ℝ)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16) (hb : |b| ≤ B)
    (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n a b) r) :
    (1/4:ℝ) ≤ |Real.sin (2*Real.pi*s.re)| ∧
      (1/2:ℝ) ≤ ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ ∧
      s ≠ 0 ∧ HorizonNonresonant s ∧ HorizonNonresonant (-s) := by
  obtain ⟨x,hx,hx',he,_,_,_⟩ := horizon_disk_bounds_disk_geometry n a b r B ha ha' hb s hs
  have ht := horizon_disk_bounds_cell_sine n x hx hx'
  rw [←he] at ht
  have hsn : Real.sin (2*Real.pi*s.re) ≠ 0 := by intro hz; rw [hz,abs_zero] at ht; norm_num at ht
  exact ⟨ht,horizon_disk_bounds_cell_gap n s x hx hx' he,horizon_disk_bounds_sine_nonresonant s hsn⟩

/-- The two requested radii are closed-disk instances of one primitive
real-cell domain; b may be any fixed bounded imaginary displacement. -/
theorem horizon_disk_bounds_good_geometry (n : ℕ) (b B : ℝ) (hb : |b| ≤ B)
    (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n (1/8) b) (1/32)) :
    ∃ x : ℝ, (1/16:ℝ) ≤ x ∧ x ≤ 7/16 ∧
      s.re = -((n:ℝ)/2+x) ∧ |s.im| ≤ B+1/32 ∧ s.re < 0 ∧
      (n:ℝ)/2+1/16 ≤ ‖s‖ :=
  horizon_disk_bounds_disk_geometry n (1/8) b (1/32) B (by norm_num) (by norm_num) hb s hs

theorem horizon_disk_bounds_quarter_geometry (n : ℕ) (b B : ℝ) (hb : |b| ≤ B)
    (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n (1/4) b) (1/8)) :
    ∃ x : ℝ, (1/16:ℝ) ≤ x ∧ x ≤ 7/16 ∧
      s.re = -((n:ℝ)/2+x) ∧ |s.im| ≤ B+1/8 ∧ s.re < 0 ∧
      (n:ℝ)/2+1/16 ≤ ‖s‖ :=
  horizon_disk_bounds_disk_geometry n (1/4) b (1/8) B (by norm_num) (by norm_num) hb s hs

/-- Uniform real growth exponent over a WHOLE fixed frequency disk. -/
theorem horizon_disk_bounds_disk_realpart (n : ℕ) (a b r : ℝ)
    (ha : (1/16:ℝ) ≤ a-r) (ha' : a+r ≤ 7/16)
    (s : ℂ) (hs : s ∈ closedBall (horizonDiskCenter n a b) r) :
    |s.re| ≤ (n:ℝ)/2+a+r := by
  obtain ⟨x,hx,hx',he,_,hneg,_⟩ := horizon_disk_bounds_disk_geometry n a b r |b|
    ha ha' le_rfl s hs
  have hn : ‖s-horizonDiskCenter n a b‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hs
  have hr := (Complex.abs_re_le_norm (s-horizonDiskCenter n a b)).trans hn
  have hr' : (s-horizonDiskCenter n a b).re = s.re+((n:ℝ)/2+a) := by simp [horizonDiskCenter]; ring
  rw [hr',abs_le] at hr
  rw [abs_of_neg hneg]
  linarith

end RWZ
