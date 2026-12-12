import RWZ.LowFrequencyBranchFirstClosedBounds
import RWZ.LowFrequencyBranchFirstZeroIntegral
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.MeanValue

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def regularPrimitive (ell : ℕ) : ℂ → ℂ :=
  strengthContourPrimitive (SphericalVolterraPrimitive.forcingRemainder ell) 0

theorem actual_regular_primitive_ready (ell : ℕ) (hell : 1 ≤ ell) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℂ, ‖w‖ < r →
      HasDerivAt (regularPrimitive ell) (SphericalVolterraPrimitive.forcingRemainder ell w) w := by
  obtain ⟨r,hr,ha⟩ := (SphericalVolterraPrimitive.forcing_remainder_analytic ell hell).exists_ball_analyticOnNhd
  refine ⟨r,hr,?_⟩
  intro w hw
  exact strength_contour_construct_primitive Metric.isOpen_ball
    ((convex_ball (0:ℂ) r).starConvex (Metric.mem_ball_self hr))
    (fun z hz => (ha z hz).differentiableAt.hasDerivAt) ha.deriv.continuousOn
    (by simpa only [Metric.mem_ball,dist_zero_right] using hw)

theorem actual_regular_primitive_zero (ell : ℕ) : regularPrimitive ell 0=0 := by
  simp only [regularPrimitive,strengthContourPrimitive,sub_self,zero_mul,integral_zero]

theorem actual_regular_primitive_continuous (ell : ℕ) (hell : 1 ≤ ell) :
    ContinuousAt (regularPrimitive ell) 0 := by
  obtain ⟨r,hr,hd⟩ := actual_regular_primitive_ready ell hell
  exact (hd 0 (by simpa only [norm_zero] using hr)).continuousAt

/-- The constructed SAME RHP primitive has one common finite part at
the origin, with its actual double pole, unit logarithm and a genuine
regular primitive vanishing at zero. The constant is derived from
zero derivative on a connected half disk; it is not a bank premise. -/
theorem actual_closed_primitive_germ (ell : ℕ) (hell : 1 ≤ ell) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℂ, ∀ w : ℂ, ‖w‖ < r → 0 < w.re →
      closedPrimitive ell w= -ZeroTail.poleCoefficient ell/w+Complex.log w+K+regularPrimitive ell w := by
  obtain ⟨r1,hr1,hJ⟩ := actual_regular_primitive_ready ell hell
  have hpp := SphericalVolterraPrimitive.forcing_principal_part ell hell
  have hpp0 : ∀ᶠ w : ℂ in 𝓝 0, w≠0 → SphericalVolterraPrimitive.forcing ell w=
      ZeroTail.poleCoefficient ell/w^2+1/w+SphericalVolterraPrimitive.forcingRemainder ell w := by
    simpa only [mem_compl_iff,mem_singleton_iff,ZeroTail.poleCoefficient,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] using eventually_nhdsWithin_iff.mp hpp
  obtain ⟨r2,hr2,hp⟩ := Metric.eventually_nhds_iff.mp hpp0
  let r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  let S : Set ℂ := Metric.ball 0 r ∩ {w : ℂ | 0 < w.re}
  let G := fun w : ℂ => -ZeroTail.poleCoefficient ell/w+Complex.log w+regularPrimitive ell w
  have hS : IsOpen S := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hconn : IsPreconnected S := ((convex_ball (0:ℂ) r).inter (convex_halfSpace_re_gt (0:ℝ))).isPreconnected
  have hd (w : ℂ) (hw : w ∈ S) : HasDerivAt (fun w : ℂ => closedPrimitive ell w-G w) 0 w := by
    have hw1 : ‖w‖ < r1 := (show ‖w‖ < r from by
      simpa only [Metric.mem_ball,dist_zero_right] using hw.1).trans_le (min_le_left _ _)
    have hw2 : dist w (0:ℂ) < r2 := by
      rw [dist_zero_right]
      exact (show ‖w‖ < r from by simpa only [Metric.mem_ball,dist_zero_right] using hw.1).trans_le (min_le_right _ _)
    have hwr : 0 < w.re := hw.2
    have hw0 : w≠0 := Complex.slitPlane_ne_zero (Or.inl hwr)
    have hneg : HasDerivAt (fun z : ℂ => -ZeroTail.poleCoefficient ell/z)
        (ZeroTail.poleCoefficient ell/w^2) w := by
      apply (((hasDerivAt_id w).inv hw0).const_mul (-ZeroTail.poleCoefficient ell)).congr_deriv
      simp only [id_eq]
      ring
    have hg : HasDerivAt G (SphericalVolterraPrimitive.forcing ell w) w := by
      apply ((hneg.add (Complex.hasDerivAt_log (Or.inl hwr))).add (hJ w hw1)).congr_deriv
      simpa only [one_div] using (hp hw2 hw0).symm
    simpa only [sub_self] using (actual_closed_primitive_derivative ell hwr).sub hg
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => closedPrimitive ell w-G w) S :=
    fun w hw => (hd w hw).differentiableAt.differentiableWithinAt
  have hzero : S.EqOn (deriv (fun w : ℂ => closedPrimitive ell w-G w)) 0 :=
    fun w hw => (hd w hw).deriv
  obtain ⟨K,hK⟩ := hS.exists_is_const_of_deriv_eq_zero hconn hdiff hzero
  refine ⟨r,hr,K,?_⟩
  intro w hw hwr
  have hs : w ∈ S := ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hw,hwr⟩
  have hh := hK w hs
  dsimp only [G] at hh
  linear_combination hh

end RWZ.LowFrequencyBranchFirst.FreePath
