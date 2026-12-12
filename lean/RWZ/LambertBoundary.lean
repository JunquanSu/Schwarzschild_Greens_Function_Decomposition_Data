import RWZ.LambertPhysical

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

theorem lambert_phi_lipschitz_radius (z u v : ℂ) (r : ℝ)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖lambertPhi z u-lambertPhi z v‖ ≤ ‖z‖*Real.exp (r-1)*‖u-v‖ := by
  have hb (t : ℂ) (ht : t ∈ Metric.closedBall (0:ℂ) r) :
      ‖lambertPhi z t‖ ≤ ‖z‖*Real.exp (r-1) := by
    have ht' : ‖t‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using ht
    unfold lambertPhi
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    apply Real.exp_le_exp.mpr
    simp only [sub_re,one_re]
    linarith [Complex.re_le_norm t]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (lambert_phi_derivative z t).hasDerivWithinAt) hb (convex_closedBall (0:ℂ) r)
    (by simpa only [mem_closedBall,dist_zero_right] using hv)
    (by simpa only [mem_closedBall,dist_zero_right] using hu)

/-- Uniqueness at the critical source endpoint, where the contraction constant
reaches one. The imaginary part uses strict |sin y|<|y|; the real part uses
strict exp convexity. No inverse boundary continuity is assumed. -/
theorem lambert_critical_unique (t : ℂ) (ht : ‖t‖ ≤ 1)
    (he : t = Complex.exp (t-1)) : t = 1 := by
  have hre : t.re ≤ 1 := (Complex.re_le_norm t).trans ht
  have hE : Real.exp (t.re-1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have him := congrArg Complex.im he
  simp only [Complex.exp_im,sub_im,one_im,sub_zero,sub_re,one_re] at him
  have hy : t.im = 0 := by
    by_contra hh
    have hs := Real.abs_sin_lt_abs hh
    have ha := congrArg abs him
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at ha
    have hb := mul_le_of_le_one_left (abs_nonneg (Real.sin t.im)) hE
    linarith
  have hreal := congrArg Complex.re he
  simp only [Complex.exp_re,sub_im,one_im,sub_zero,sub_re,one_re,hy,Real.cos_zero,mul_one] at hreal
  have hx : t.re = 1 := by
    by_contra hh
    have hs := Real.add_one_lt_exp (sub_ne_zero.mpr hh)
    linarith
  exact Complex.ext (by simpa using hx) (by simpa using hy)

theorem lambert_closed_root_strict {z t : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (ht : ‖t‖ ≤ 1) (he : t = z*Complex.exp (t-1)) : ‖t‖ < 1 := by
  by_contra hh
  have hn : ‖t‖ = 1 := le_antisymm ht (le_of_not_gt hh)
  have hnorm := congrArg norm he
  rw [norm_mul,Complex.norm_exp,hn] at hnorm
  simp only [sub_re,one_re] at hnorm
  have hre : t.re ≤ 1 := (Complex.re_le_norm t).trans ht
  have hE : Real.exp (t.re-1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE' : 1 ≤ Real.exp (t.re-1) := by
    calc
      1 = ‖z‖*Real.exp (t.re-1) := hnorm
      _ ≤ 1*Real.exp (t.re-1) := mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ = _ := one_mul _
  have hreq : t.re = 1 := by
    have h := (Real.exp_eq_one_iff _).mp (le_antisymm hE hE')
    linarith
  have hi : t.im = 0 := by
    have hs := Complex.sq_norm_sub_sq_re t
    rw [hn,hreq] at hs
    nlinarith [sq_nonneg t.im]
  have ht1 : t = 1 := Complex.ext (by simpa using hreq) (by simpa using hi)
  apply hz1
  rw [ht1] at he
  simpa using he.symm

theorem lambert_closed_root_unique {z t u : ℂ} (hz : ‖z‖ ≤ 1)
    (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (het : t = z*Complex.exp (t-1)) (heu : u = z*Complex.exp (u-1)) : t = u := by
  by_cases hz1 : z = 1
  · subst z
    simp only [one_mul] at het heu
    exact (lambert_critical_unique t ht het).trans (lambert_critical_unique u hu heu).symm
  · have htl := lambert_closed_root_strict hz hz1 ht het
    have hul := lambert_closed_root_strict hz hz1 hu heu
    let r := max ‖t‖ ‖u‖
    have hr : r < 1 := max_lt htl hul
    have hE : Real.exp (r-1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hK : ‖z‖*Real.exp (r-1) < 1 := by
      exact (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans_lt (by simpa using hE)
    have hb := lambert_phi_lipschitz_radius z t u r (le_max_left _ _) (le_max_right _ _)
    change ‖z*Complex.exp (t-1)-z*Complex.exp (u-1)‖ ≤ _ at hb
    rw [←het,←heu] at hb
    have hn : ‖t-u‖ = 0 := by nlinarith [norm_nonneg (t-u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Boundary existence is obtained as a compact limit of actual interior
fixed points. A boundary fixed point is not postulated. -/
theorem lambert_closed_root_exists (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 1 ∧ t = z*Complex.exp (t-1) := by
  let a : ℕ → ℝ := fun n => 1-1/((n:ℝ)+1)
  let zn : ℕ → ℂ := fun n => (a n:ℂ)*z
  have ha0 (n : ℕ) : 0 ≤ a n := by
    have h : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n])
    dsimp [a]
    linarith
  have ha1 (n : ℕ) : a n < 1 := by
    dsimp [a]
    have h : 0 < 1/((n:ℝ)+1) := by positivity
    linarith
  have hzn (n : ℕ) : ‖zn n‖ < 1 := by
    dsimp [zn]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha0 n)]
    exact (mul_le_mul_of_nonneg_left hz (ha0 n)).trans_lt (by simpa using ha1 n)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
  have hzlim : Tendsto zn atTop (𝓝 z) := by
    have h := ((Complex.continuous_ofReal.tendsto 1).comp ha).mul_const z
    simpa only [ofReal_one,one_mul] using h
  have htin (n : ℕ) : physicalLambertT (zn n) ∈ Metric.closedBall (0:ℂ) 1 := by
    have h := ((physical_lambert_fixed (zn n) (hzn n)).2).trans (hzn n).le
    simpa only [mem_closedBall,dist_zero_right] using h
  obtain ⟨t,ht,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq htin
  refine ⟨t,by simpa only [mem_closedBall,dist_zero_right] using ht,?_⟩
  have hzsub := hzlim.comp hφ.tendsto_atTop
  have hExp := (Complex.continuous_exp.tendsto (t-1)).comp (hlim.sub_const 1)
  have hprod := hzsub.mul hExp
  have hleft : Tendsto (fun n => physicalLambertT (zn (φ n))) atTop (𝓝 (z*Complex.exp (t-1))) := by
    apply hprod.congr'
    exact Eventually.of_forall (fun n => (physical_lambert_fixed (zn (φ n)) (hzn (φ n))).1.symm)
  exact tendsto_nhds_unique hlim hleft

noncomputable def closedLambertT (z : ℂ) : ℂ :=
  if hz : ‖z‖ ≤ 1 then Classical.choose (lambert_closed_root_exists z hz) else 0

theorem closed_lambert_spec (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖closedLambertT z‖ ≤ 1 ∧ closedLambertT z = z*Complex.exp (closedLambertT z-1) := by
  rw [closedLambertT,dif_pos hz]
  exact Classical.choose_spec (lambert_closed_root_exists z hz)

theorem closed_lambert_eq_open (z : ℂ) (hz : ‖z‖ < 1) :
    closedLambertT z = physicalLambertT z := by
  have hc := closed_lambert_spec z hz.le
  exact physical_lambert_unique z _ hz hc.1 hc.2

theorem closed_lambert_critical : closedLambertT 1 = 1 := by
  have hc := closed_lambert_spec 1 (by norm_num)
  apply lambert_critical_unique _ hc.1
  simpa only [one_mul] using hc.2

noncomputable def lambertForward (t : ℂ) : ℂ := t*Complex.exp (1-t)

theorem closed_lambert_forward (z : ℂ) (hz : ‖z‖ ≤ 1) :
    lambertForward (closedLambertT z) = z := by
  have hc := (closed_lambert_spec z hz).2
  unfold lambertForward
  calc
    _ = (z*Complex.exp (closedLambertT z-1))*Complex.exp (1-closedLambertT z) := by nth_rw 1 [hc]
    _ = z := by rw [mul_assoc,←Complex.exp_add]; simp

theorem lambert_root_of_forward {z t : ℂ} (he : lambertForward t = z) :
    t = z*Complex.exp (t-1) := by
  calc
    t = t*(Complex.exp (1-t)*Complex.exp (t-1)) := by rw [←Complex.exp_add]; simp
    _ = lambertForward t*Complex.exp (t-1) := by unfold lambertForward; ring
    _ = _ := by rw [he]

/-- Continuous physical extension to the whole closed disk, obtained from
compactness, the exact inverse and uniqueness of every closed-disk root.
The critical point is included without using a strict contraction there. -/
theorem closed_lambert_continuous :
    ContinuousOn closedLambertT (Metric.closedBall (0:ℂ) 1) := by
  intro z hz
  apply (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hc := (closed_lambert_spec w (by simpa only [mem_closedBall,dist_zero_right] using hw)).1
    simpa only [mem_closedBall,dist_zero_right] using hc
  · intro t ht hcluster
    have hfc : ContinuousAt lambertForward t := by unfold lambertForward; fun_prop
    have himage := hcluster.continuousAt_comp hfc
    have hi : Tendsto (lambertForward ∘ closedLambertT)
        (𝓝[Metric.closedBall (0:ℂ) 1] z) (𝓝 z) := by
      apply (continuousWithinAt_id.tendsto).congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (closed_lambert_forward w (by simpa only [mem_closedBall,dist_zero_right] using hw)).symm
    have he : lambertForward t = z := eq_of_nhds_neBot (himage.clusterPt.mono hi)
    have hc := closed_lambert_spec z (by simpa only [mem_closedBall,dist_zero_right] using hz)
    exact lambert_closed_root_unique
      (by simpa only [mem_closedBall,dist_zero_right] using hz)
      (by simpa only [mem_closedBall,dist_zero_right] using ht) hc.1
      (lambert_root_of_forward he) hc.2

/-- The physical open-disk branch tends to its critical value from every
interior approach, not just along a real radial line. -/
theorem physical_lambert_critical_limit :
    Tendsto physicalLambertT (𝓝[Metric.ball (0:ℂ) 1] (1:ℂ)) (𝓝 1) := by
  have hc := (closed_lambert_continuous (1:ℂ) (by simp)).mono ball_subset_closedBall
  change Tendsto closedLambertT (𝓝[Metric.ball (0:ℂ) 1] (1:ℂ)) (𝓝 (closedLambertT 1)) at hc
  rw [closed_lambert_critical] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact closed_lambert_eq_open w (by simpa only [mem_ball,dist_zero_right] using hw)

theorem physical_complex_rho_critical_limit :
    Tendsto physicalComplexRho (𝓝[Metric.ball (0:ℂ) 1] (1:ℂ)) (𝓝 0) := by
  have h := physical_lambert_critical_limit.const_sub 1
  simpa only [sub_self] using h
end RWZ
