import RWZ.ExteriorCriticalReturnBank

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint
open scoped Topology

/-- Actual reciprocal free-mode errors on the whole frequency disk. The
large imaginary part of the free generator cancels BEFORE taking norms.
Only the actual past segment mass enters linearly; no matching seed is used. -/
theorem return_actual_mode_errors (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight Real.pi < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      8*(a+1) ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      let δ := 1/sqrt R
      let T := Real.pi-δ
      let q := fun t => (returnState ell a R B s δ t).1
      let p := fun t => (returnState ell a R B s δ t).2
      ‖plusMode (returnK s) q p T-(q 0+p 0)‖ ≤ C/sqrt R ∧
      ‖minusMode (returnK s) q p T-(q 0-p 0)‖ ≤ C/sqrt R := by
  obtain ⟨M,hM,hstate⟩ := return_state_uniform ell hell ha hB
  let C := 2*Real.exp (a*Real.pi)*M*exteriorCriticalReturnConstant ell
  have hK := exterior_critical_return_constant_positive ell
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R s hR hs
  have hR1 : 1 ≤ R := by linarith
  have hRp : 0 < R := by linarith
  have haR : 2*a ≤ R := by linarith
  let δ := 1/sqrt R
  let T := Real.pi-δ
  let q := fun t => (returnState ell a R B s δ t).1
  let p := fun t => (returnState ell a R B s δ t).2
  let w := returnWeight ell (1/R) δ s
  let k := returnK s
  change ‖plusMode k q p T-(q 0+p 0)‖ ≤ C/sqrt R ∧
    ‖minusMode k q p T-(q 0-p 0)‖ ≤ C/sqrt R
  have hw : Continuous w := return_weight_continuous ell hell (one_div_pos.mpr hRp) δ s
  have hr (t : ℝ) := return_actual_rows ell hell a B hRp s δ t
  have hq (t : ℝ) : HasDerivAt q (k*p t) t := (hr t).1
  have hp (t : ℝ) : HasDerivAt p (k*q t+w t*q t) t := (hr t).2
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hq t).continuousAt)
  obtain ⟨hδ,hδπ⟩ := return_disk_gap hR1
  have hT : 0 ≤ T := by dsimp [T,δ]; linarith
  have hTB : T ≤ Real.pi := by dsimp [T,δ]; linarith
  have hqM (t : ℝ) (ht : t ∈ Icc 0 T) : ‖q t‖ ≤ M :=
    (norm_fst_le (returnState ell a R B s δ t)).trans
      (hstate R s δ t hR hs hδ hδπ ht)
  have him : |s.im| ≤ a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hk : |k.re| ≤ a := by simpa [k,returnK,Complex.mul_re] using him
  have hkn : |(-k).re| ≤ a := by simpa only [Complex.neg_re,abs_neg] using hk
  have hm : (∫ u in (0:ℝ)..T, ‖w u‖) ≤ 2*exteriorCriticalReturnConstant ell/sqrt R :=
    return_disk_actual_mass ell hell hR1 haR hs
  have bound (j : ℂ) (hj : |j.re| ≤ a) :
      ‖∫ u in (0:ℝ)..T, Complex.exp (j*(u:ℂ))*w u*q u‖ ≤ C/sqrt R := by
    have hb := scaled_mode_source_bound (E:=1) (a:=a) (B:=Real.pi) (T:=T) (M:=M) (D:=1)
      (by norm_num) hw hqc ha.le hM.le (by norm_num) hj hT hTB hqM (by norm_num)
    have he : ‖∫ u in (0:ℝ)..T, Complex.exp (j*(u:ℂ))*w u*q u/(2*(1:ℂ))‖ =
        ‖∫ u in (0:ℝ)..T, Complex.exp (j*(u:ℂ))*w u*q u‖/2 := by
      rw [intervalIntegral.integral_div,norm_div]
      norm_num
    rw [he] at hb
    have hraw : ‖∫ u in (0:ℝ)..T, Complex.exp (j*(u:ℂ))*w u*q u‖ ≤
        (Real.exp (a*Real.pi)*M)*(∫ u in (0:ℝ)..T, ‖w u‖) := by
      nlinarith only [hb]
    exact hraw.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.exp (a*Real.pi)*M)).trans_eq
      (by dsimp [C]; ring))
  constructor
  · rw [plus_mode_integral hw hq hp]
    simpa only [add_sub_cancel_left] using bound (-k) hkn
  · rw [minus_mode_integral hw hq hp]
    have he : (q 0-p 0-(∫ u in (0:ℝ)..T, Complex.exp (k*(u:ℂ))*w u*q u))-
        (q 0-p 0) = -(∫ u in (0:ℝ)..T, Complex.exp (k*(u:ℂ))*w u*q u) := by ring
    rw [he,norm_neg]
    exact bound k hk

end RWZ.ExteriorCriticalReturn
