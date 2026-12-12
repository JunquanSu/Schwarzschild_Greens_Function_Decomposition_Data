import RWZ.GreenKernelPhysical

/-! Actual quotient-to-Born identification. Finite identities and endpoint
limits precede the whole-line integral equation; none is assumed.
-/
namespace RWZ.GreenKernel
open Set Filter MeasureTheory
open scoped Topology

theorem free_integral_left {z : ℂ} {V : ℝ → ℝ} (hVc : Continuous V)
    {f fp : ℝ → ℂ} (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t)
    {a b x : ℝ} (hab : a ≤ b) (hb : b ≤ x) :
    (∫ t in a..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) =
      (leftTrace z f fp x b-leftTrace z f fp x a)/(-2*z) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hfd t).continuousAt)
  have hcont : Continuous
      (fun t : ℝ => Complex.exp (z*((t-x:ℝ):ℂ))*(V t:ℂ)*f t) := by fun_prop
  calc
    _ = ∫ t in a..b,
        (Complex.exp (z*((t-x:ℝ):ℂ))*(V t:ℂ)*f t)/(-2*z) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [freeKernel_i_left z (ht.2.trans hb)]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => leftTrace_hasDeriv hfd hfpd x t) (hcont.intervalIntegrable a b)]

theorem free_integral_right {z : ℂ} {V : ℝ → ℝ} (hVc : Continuous V)
    {f fp : ℝ → ℂ} (hfd : ∀ t, HasDerivAt f (fp t) t)
    (hfpd : ∀ t, HasDerivAt fp ((z^2+(V t:ℂ))*f t) t)
    {a b x : ℝ} (hab : a ≤ b) (ha : x ≤ a) :
    (∫ t in a..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*f t) =
      (rightTrace z f fp x b-rightTrace z f fp x a)/(-2*z) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr
    (fun t => (hfd t).continuousAt)
  have hcont : Continuous
      (fun t : ℝ => Complex.exp (z*((x-t:ℝ):ℂ))*(V t:ℂ)*f t) := by fun_prop
  calc
    _ = ∫ t in a..b,
        (Complex.exp (z*((x-t:ℝ):ℂ))*(V t:ℂ)*f t)/(-2*z) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [freeKernel_i_right z (ha.trans ht.1)]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => rightTrace_hasDeriv hfd hfpd x t) (hcont.intervalIntegrable a b)]

variable {A : ℝ → ℂ}

noncomputable def columnLeft (H U : ClassicalSolution A) (y t : ℝ) : ℂ :=
  H.value t*U.value y/denominator H U
noncomputable def columnLeftPrime (H U : ClassicalSolution A) (y t : ℝ) : ℂ :=
  deriv H.value t*U.value y/denominator H U
noncomputable def columnRight (H U : ClassicalSolution A) (y t : ℝ) : ℂ :=
  H.value y*U.value t/denominator H U
noncomputable def columnRightPrime (H U : ClassicalSolution A) (y t : ℝ) : ℂ :=
  H.value y*deriv U.value t/denominator H U

theorem columnLeft_hasDeriv (H U : ClassicalSolution A) (y t : ℝ) :
    HasDerivAt (columnLeft H U y) (columnLeftPrime H U y t) t :=
  ((H.hasDeriv_value t).mul_const (U.value y)).div_const _

theorem columnRight_hasDeriv (H U : ClassicalSolution A) (y t : ℝ) :
    HasDerivAt (columnRight H U y) (columnRightPrime H U y t) t :=
  ((U.hasDeriv_value t).const_mul (H.value y)).div_const _

theorem columnLeftPrime_hasDeriv (H U : ClassicalSolution A) (y t : ℝ) :
    HasDerivAt (columnLeftPrime H U y) (A t*columnLeft H U y t) t := by
  convert ((H.hasDeriv_first t).mul_const (U.value y)).div_const (denominator H U) using 1
  dsimp [columnLeft]
  ring

theorem columnRightPrime_hasDeriv (H U : ClassicalSolution A) (y t : ℝ) :
    HasDerivAt (columnRightPrime H U y) (A t*columnRight H U y t) t := by
  convert ((U.hasDeriv_first t).const_mul (H.value y)).div_const (denominator H U) using 1
  dsimp [columnRight]
  ring

theorem column_match (H U : ClassicalSolution A) (y : ℝ) :
    columnRight H U y y = columnLeft H U y y := rfl

theorem column_jump (H U : ClassicalSolution A) (hW : denominator H U ≠ 0) (y : ℝ) :
    columnRightPrime H U y y-columnLeftPrime H U y y = 1 := by
  calc
    _ = wronskianAt H U y/denominator H U := by
      dsimp [columnRightPrime,columnLeftPrime,wronskianAt,RWZ.wronskian]
      ring
    _ = 1 := by rw [wronskianAt_eq_denominator,div_self hW]

theorem column_kernel_left (H U : ClassicalSolution A) {y t : ℝ} (ht : t ≤ y) :
    radialKernel H U t y = columnLeft H U y t :=
  kernel_of_le _ _ _ ht
theorem column_kernel_right (H U : ClassicalSolution A) {y t : ℝ} (ht : y ≤ t) :
    radialKernel H U t y = columnRight H U y t :=
  kernel_of_ge _ _ _ ht

/-- Exact finite Lippmann--Schwinger formula for the actual two-solution
quotient, with both exterior endpoint terms still present. -/
theorem radialKernel_finite_LS {z : ℂ} (hz : z ≠ 0)
    {V : ℝ → ℝ} (hVc : Continuous V)
    (H U : ClassicalSolution (fun t => z^2+(V t:ℂ))) (hW : denominator H U ≠ 0)
    {a b x y : ℝ} (hax : a ≤ x) (hay : a ≤ y) (hxb : x ≤ b) (hyb : y ≤ b) :
    radialKernel H U x y = freeKernel (Complex.I*z) x y +
      (∫ t in a..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*radialKernel H U t y) +
      (leftTrace z (columnLeft H U y) (columnLeftPrime H U y) x a -
        rightTrace z (columnRight H U y) (columnRightPrime H U y) x b)/(-2*z) := by
  have hg : Continuous (fun t => radialKernel H U t y) :=
    (radialKernel_continuous H U).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous
      (fun t => freeKernel (Complex.I*z) x t*(V t:ℂ)*radialKernel H U t y) := by
    unfold freeKernel
    fun_prop
  have hcut : (∫ t in a..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*radialKernel H U t y) =
      (∫ t in a..y, freeKernel (Complex.I*z) x t*(V t:ℂ)*columnLeft H U y t) +
      (∫ t in y..b, freeKernel (Complex.I*z) x t*(V t:ℂ)*columnRight H U y t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a y) (hc.intervalIntegrable y b)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hay] at ht
      dsimp only
      rw [column_kernel_left H U ht.2]
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hyb] at ht
      dsimp only
      rw [column_kernel_right H U ht.1]
  rcases le_total x y with hxy | hyx
  · have hF := finite_free_representation hz hVc (columnLeft_hasDeriv H U y)
      (columnLeftPrime_hasDeriv H U y) hax hxy
    have hR := free_integral_right hVc (columnRight_hasDeriv H U y)
      (columnRightPrime_hasDeriv H U y) hyb hxy
    have hj : rightTrace z (columnRight H U y) (columnRightPrime H U y) x y -
        rightTrace z (columnLeft H U y) (columnLeftPrime H U y) x y =
        Complex.exp (z*((x-y:ℝ):ℂ)) := by
      dsimp only [rightTrace]
      calc
        _ = Complex.exp (z*((x-y:ℝ):ℂ))*
            (columnRightPrime H U y y-columnLeftPrime H U y y) +
          Complex.exp (z*((x-y:ℝ):ℂ))*z*
            (columnRight H U y y-columnLeft H U y y) := by ring
        _ = _ := by rw [column_jump H U hW,column_match]; ring
    rw [hcut,hR,freeKernel_i_right z hxy,column_kernel_left H U hxy]
    have hd := congrArg (fun w : ℂ => w/(-2*z)) hj
    linear_combination hF + hd
  · have hF := finite_free_representation hz hVc (columnRight_hasDeriv H U y)
      (columnRightPrime_hasDeriv H U y) hyx hxb
    have hL := free_integral_left hVc (columnLeft_hasDeriv H U y)
      (columnLeftPrime_hasDeriv H U y) hay hyx
    have hj : leftTrace z (columnRight H U y) (columnRightPrime H U y) x y -
        leftTrace z (columnLeft H U y) (columnLeftPrime H U y) x y =
        Complex.exp (z*((y-x:ℝ):ℂ)) := by
      dsimp only [leftTrace]
      calc
        _ = Complex.exp (z*((y-x:ℝ):ℂ))*
            (columnRightPrime H U y y-columnLeftPrime H U y y) -
          Complex.exp (z*((y-x:ℝ):ℂ))*z*
            (columnRight H U y y-columnLeft H U y y) := by ring
        _ = _ := by rw [column_jump H U hW,column_match]; ring
    rw [hcut,hL,freeKernel_i_left z hyx,column_kernel_right H U hyx]
    have hd := congrArg (fun w : ℂ => w/(-2*z)) hj
    linear_combination hF + hd

theorem radialKernel_LS {z : ℂ} (hz : 0 < z.re)
    {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (H U : ClassicalSolution (fun t => z^2+(V t:ℂ))) (hW : denominator H U ≠ 0)
    (hHbot : Tendsto H.value atBot (𝓝 0))
    (hHpbot : Tendsto (deriv H.value) atBot (𝓝 0))
    (hUtop : Tendsto U.value atTop (𝓝 0))
    (hUptop : Tendsto (deriv U.value) atTop (𝓝 0)) (x y : ℝ) :
    radialKernel H U x y = freeKernel (Complex.I*z) x y +
      ∫ t, freeKernel (Complex.I*z) x t*(V t:ℂ)*radialKernel H U t y := by
  have hz0 : z ≠ 0 := by intro he; simp [he] at hz
  have hg : Continuous (fun t => radialKernel H U t y) :=
    (radialKernel_continuous H U).comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB,hb⟩ := continuous_decay_bounded hg
    (radialKernel_decay_atBot H U y hHbot) (radialKernel_decay_atTop H U y hUtop)
  have hi := (bounded_born_operator (k:=Complex.I*z)
    (by simpa using hz.le) hV hg hB.le hb x).1
  have hl : Tendsto (columnLeft H U y) atBot (𝓝 0) := by
    simpa only [columnLeft, zero_mul, zero_div] using
      (hHbot.mul_const (U.value y)).div_const (denominator H U)
  have hlp : Tendsto (columnLeftPrime H U y) atBot (𝓝 0) := by
    simpa only [columnLeftPrime, zero_mul, zero_div] using
      (hHpbot.mul_const (U.value y)).div_const (denominator H U)
  have hr : Tendsto (columnRight H U y) atTop (𝓝 0) := by
    simpa only [columnRight, mul_zero, zero_div] using
      (hUtop.const_mul (H.value y)).div_const (denominator H U)
  have hrp : Tendsto (columnRightPrime H U y) atTop (𝓝 0) := by
    simpa only [columnRightPrime, mul_zero, zero_div] using
      (hUptop.const_mul (H.value y)).div_const (denominator H U)
  have hbnd := ((leftTrace_atBot hz x hl hlp).comp tendsto_neg_atTop_atBot).sub
    (rightTrace_atTop hz x hr hrp)
  have ht := ((symmetric_integral_tendsto hi).const_add
    (freeKernel (Complex.I*z) x y)).add (hbnd.div_const (-2*z))
  simp only [sub_zero,zero_div,add_zero] at ht
  have hc : Tendsto (fun _ : ℝ => radialKernel H U x y) atTop
      (𝓝 (freeKernel (Complex.I*z) x y +
        ∫ t, freeKernel (Complex.I*z) x t*(V t:ℂ)*radialKernel H U t y)) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (max |x| |y|+1)] with R hR
    have hx := abs_le.mp (show |x| ≤ R by linarith [le_max_left |x| |y|])
    have hy := abs_le.mp (show |y| ≤ R by linarith [le_max_right |x| |y|])
    exact (radialKernel_finite_LS hz0 hVc H U hW
      (show -R ≤ x by linarith [hx.1]) (show -R ≤ y by linarith [hy.1]) hx.2 hy.2).symm
  exact tendsto_nhds_unique tendsto_const_nhds hc

theorem born_sum_control {k : ℂ} (hk : 0 ≤ k.im) {V : ℝ → ℝ}
    (hV : Integrable V) (hs : potentialMass V < 2*‖k‖) (y : ℝ) :
    Continuous (fun x => ∑' n, bornTerm V k y n x) ∧
      ∀ x, ‖∑' n, bornTerm V k y n x‖ ≤ 1/(2*‖k‖-potentialMass V) := by
  have hq : 0 ≤ potentialMass V := integral_nonneg (fun t => abs_nonneg _)
  have hn : 0 < 2*‖k‖ := lt_of_le_of_lt hq hs
  let r := potentialMass V/(2*‖k‖)
  have hr0 : 0 ≤ r := div_nonneg hq hn.le
  have hr1 : r < 1 := (div_lt_one hn).2 hs
  have ha : Summable (fun n : ℕ => (1/(2*‖k‖))*r^n) :=
    (hasSum_geometric_of_lt_one hr0 hr1).summable.mul_left _
  constructor
  · apply continuous_tsum (fun n => (born_term_control y hk hV n).1) ha
    intro n x
    apply ((born_term_control y hk hV n).2 x).trans
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _)
  · intro x
    apply (born_series_bound x y hk hV hs).2.trans
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.le)
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (abs_nonneg _)

theorem bounded_LS_unique {k : ℂ} (hk : 0 ≤ k.im) {V : ℝ → ℝ}
    (hV : Integrable V) (hs : potentialMass V < 2*‖k‖)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hbf : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖f t‖ ≤ B)
    (hbg : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖g t‖ ≤ B) (y : ℝ)
    (hfLS : ∀ x, f x = freeKernel k x y + ∫ t, freeKernel k x t*(V t:ℂ)*f t)
    (hgLS : ∀ x, g x = freeKernel k x y + ∫ t, freeKernel k x t*(V t:ℂ)*g t) :
    f = g := by
  obtain ⟨Bf,hBf,hfb⟩ := hbf
  obtain ⟨Bg,hBg,hgb⟩ := hbg
  have hdiff : ∀ t, ‖f t-g t‖ ≤ Bf+Bg :=
    fun t => (norm_sub_le _ _).trans (add_le_add (hfb t) (hgb t))
  have hzero : (fun t => f t-g t) = 0 := by
    apply bounded_fixedPoint_zero hk hV hs (hf.sub hg) ⟨Bf+Bg,hdiff⟩
    intro x
    have hfi := (bounded_born_operator hk hV hf hBf hfb x).1
    have hgi := (bounded_born_operator hk hV hg hBg hgb x).1
    simp only [mul_sub]
    rw [integral_sub hfi hgi,hfLS x,hgLS x]
    ring
  funext t
  exact sub_eq_zero.mp (congrFun hzero t)

theorem radialKernel_eq_born {z : ℂ} (hz : 0 < z.re)
    {V : ℝ → ℝ} (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < 2*‖z‖)
    (H U : ClassicalSolution (fun t => z^2+(V t:ℂ))) (hW : denominator H U ≠ 0)
    (hHbot : Tendsto H.value atBot (𝓝 0))
    (hHpbot : Tendsto (deriv H.value) atBot (𝓝 0))
    (hUtop : Tendsto U.value atTop (𝓝 0))
    (hUptop : Tendsto (deriv U.value) atTop (𝓝 0)) (x y : ℝ) :
    radialKernel H U x y = ∑' n, bornTerm V (Complex.I*z) y n x := by
  have hk : 0 ≤ (Complex.I*z).im := by simpa using hz.le
  have hs' : potentialMass V < 2*‖Complex.I*z‖ := by simpa [norm_mul] using hs
  have hg : Continuous (fun t => radialKernel H U t y) :=
    (radialKernel_continuous H U).comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB,hb⟩ := continuous_decay_bounded hg
    (radialKernel_decay_atBot H U y hHbot) (radialKernel_decay_atTop H U y hUtop)
  have hc := born_sum_control hk hV hs' y
  have hden : 0 ≤ 1/(2*‖Complex.I*z‖-potentialMass V) :=
    div_nonneg (by norm_num) (sub_nonneg.mpr hs'.le)
  have he := bounded_LS_unique hk hV hs' hg hc.1 ⟨B,hB.le,hb⟩
    ⟨_,hden,hc.2⟩ y
    (fun t => radialKernel_LS hz hV hVc H U hW hHbot hHpbot hUtop hUptop t y)
    (fun t => born_integral_equation t y hk hV hs')
  exact congrFun he x

/-- The actual unit-IN/unit-UP quotient, not a kernel specified by axioms. -/
noncomputable def unitKernel {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) (x y : ℝ) : ℂ :=
  radialKernel (inSolution hz hV hVc hs) (upSolution hz hV hVc hs) x y

/-- Actual nonzero-potential identification. Only the continuous L1
potential and the open construction-domain conditions are premises. -/
theorem unitKernel_eq_born {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) (x y : ℝ) :
    unitKernel hz hV hVc hs x y = ∑' n, bornTerm V (Complex.I*z) y n x :=
  radialKernel_eq_born hz hV hVc (by nlinarith [norm_nonneg z]) _ _
    (in_up_denominator_ne_zero hz hV hVc hs)
    (inSolution_decay hz hV hVc hs).1 (inSolution_decay hz hV hVc hs).2
    (upSolution_decay hz hV hVc hs).1 (upSolution_decay hz hV hVc hs).2 x y

theorem unitKernel_LS {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) (x y : ℝ) :
    unitKernel hz hV hVc hs x y = freeKernel (Complex.I*z) x y +
      ∫ t, freeKernel (Complex.I*z) x t*(V t:ℂ)*unitKernel hz hV hVc hs t y :=
  radialKernel_LS hz hV hVc _ _ (in_up_denominator_ne_zero hz hV hVc hs)
    (inSolution_decay hz hV hVc hs).1 (inSolution_decay hz hV hVc hs).2
    (upSolution_decay hz hV hVc hs).1 (upSolution_decay hz hV hVc hs).2 x y

/-- The weighted kernel bound is a consequence of identification with the
constructed Born sum. It is not an input to that identification. -/
theorem unitKernel_bound {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) (x y : ℝ) :
    ‖unitKernel hz hV hVc hs x y‖ ≤
      Real.exp (-z.re*|x-y|)/(2*‖z‖-potentialMass V) := by
  rw [unitKernel_eq_born]
  have hs' : potentialMass V < 2*‖Complex.I*z‖ := by
    simp only [norm_mul,Complex.norm_I,one_mul]
    nlinarith [norm_nonneg z]
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.I_mul_im] using
    (born_series_bound x y (by simpa using hz.le) hV hs').2

theorem unitKernel_derivative_jump {V : ℝ → ℝ} {z : ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (hs : potentialMass V < ‖z‖) (y : ℝ) :
    derivWithin (fun x => unitKernel hz hV hVc hs x y) (Ici y) y -
      derivWithin (fun x => unitKernel hz hV hVc hs x y) (Iic y) y = 1 :=
  radialKernel_derivative_jump _ _ (in_up_denominator_ne_zero hz hV hVc hs) y

theorem physical_unitKernel_eq_born (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {z : ℂ} (hz : 0 < z.re) (hs : potentialMass (physicalPotential p ell) < ‖z‖)
    (x y : ℝ) :
    unitKernel hz (physical_potential_properties p ell hell).2.1
      (physical_potential_properties p ell hell).1 hs x y =
      ∑' n, bornTerm (physicalPotential p ell) (Complex.I*z) y n x :=
  unitKernel_eq_born hz _ _ hs x y

end RWZ.GreenKernel

#print axioms RWZ.GreenKernel.radialKernel_finite_LS
#print axioms RWZ.GreenKernel.radialKernel_LS
#print axioms RWZ.GreenKernel.radialKernel_eq_born
#print axioms RWZ.GreenKernel.unitKernel_eq_born
#print axioms RWZ.GreenKernel.unitKernel_bound
#print axioms RWZ.GreenKernel.physical_unitKernel_eq_born
