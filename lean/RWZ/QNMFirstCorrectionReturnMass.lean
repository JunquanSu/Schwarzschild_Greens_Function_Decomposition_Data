import RWZ.ExteriorCriticalReturnModes
import RWZ.QNMFirstCorrectionUPTerminal

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory Metric ExteriorMatchingEndpoint ExteriorCriticalReturn
open scoped Topology

/-- Fixed gap lower-leg ACTUAL L1 mass. Its gap is independent of R;
the actual canonical return state is unchanged. -/
theorem fixed_return_mass (ell : ℕ) (hell : 2≤ell) {a R δ : ℝ} {s : ℂ}
    (hR : 1≤R) (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0<δ) (hδπ : δ≤π) :
    (∫t in (0:ℝ)..(π-δ),‖returnWeight ell (1/R) δ s t‖)≤
      (2*exteriorCriticalReturnConstant ell/δ)/R := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hm := return_weight_actual_integral ell hell (one_div_pos.mpr hRp) hδ hδπ s
  have hl := critical_collar_frequency_lower haR hs
  have hp : R*δ/2≤‖s‖*δ := by nlinarith only [mul_le_mul_of_nonneg_right hl hδ.le]
  exact hm.trans ((div_le_div_of_nonneg_left (exterior_critical_return_constant_positive ell).le
    (by positivity : 0<R*δ/2) hp).trans_eq (by ring))

/-- Reciprocal free modes of the SAME physical return state: O(1/R)
from true L1 mass, after cancelling the large imaginary free generator. -/
theorem actual_fixed_return_mode_errors (ell : ℕ) (hell : 2≤ell)
    {a B δ : ℝ} (ha : 0<a) (hB : max ExteriorCollar.farHeight π<B)
    (hδ : 0<δ) (hδπ : δ≤π) :
    ∃C : ℝ,0<C ∧ ∀(R : ℝ)(s : ℂ),8*(a+1)≤R → ‖s+(R:ℂ)‖≤a →
      let T := π-δ
      let q := fun t=>(returnState ell a R B s δ t).1
      let p := fun t=>(returnState ell a R B s δ t).2
      ‖plusMode (returnK s) q p T-(q 0+p 0)‖≤C/R ∧
      ‖minusMode (returnK s) q p T-(q 0-p 0)‖≤C/R := by
  obtain ⟨M,hM,hstate⟩ := return_state_uniform ell hell ha hB
  let C := Real.exp (a*π)*M*(2*exteriorCriticalReturnConstant ell/δ)
  have hK := exterior_critical_return_constant_positive ell
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro R s hR hs
  have hR1 : 1≤R := by linarith
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have haR : 2*a≤R := by linarith
  let T := π-δ
  let q := fun t=>(returnState ell a R B s δ t).1
  let p := fun t=>(returnState ell a R B s δ t).2
  let w := returnWeight ell (1/R) δ s
  let k := returnK s
  change ‖plusMode k q p T-(q 0+p 0)‖≤C/R ∧ ‖minusMode k q p T-(q 0-p 0)‖≤C/R
  have hw : Continuous w := return_weight_continuous ell hell (one_div_pos.mpr hRp) δ s
  have hr (t : ℝ) := return_actual_rows ell hell a B hRp s δ t
  have hq (t : ℝ) : HasDerivAt q (k*p t) t := (hr t).1
  have hp (t : ℝ) : HasDerivAt p (k*q t+w t*q t) t := (hr t).2
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t=>(hq t).continuousAt)
  have hT : 0≤T := sub_nonneg.mpr hδπ
  have hTB : T≤π := by dsimp [T];linarith only [hδ]
  have hqM (t : ℝ) (ht : t∈Icc 0 T) : ‖q t‖≤M :=
    (norm_fst_le _).trans (hstate R s δ t hR hs hδ hδπ ht)
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hk : |k.re|≤a := by simpa [k,returnK,Complex.mul_re] using him
  have hkn : |(-k).re|≤a := by simpa only [Complex.neg_re,abs_neg] using hk
  have hm : (∫t in (0:ℝ)..T,‖w t‖)≤(2*exteriorCriticalReturnConstant ell/δ)/R :=
    fixed_return_mass ell hell hR1 haR hs hδ hδπ
  have bound (j : ℂ) (hj : |j.re|≤a) :
      ‖∫u in (0:ℝ)..T,Complex.exp (j*(u:ℂ))*w u*q u‖≤C/R := by
    have hb := scaled_mode_source_bound (E:=1) (a:=a) (B:=π) (T:=T) (M:=M) (D:=1)
      (by norm_num) hw hqc ha.le hM.le (by norm_num) hj hT hTB hqM (by norm_num)
    have he : ‖∫u in (0:ℝ)..T,Complex.exp (j*(u:ℂ))*w u*q u/(2*(1:ℂ))‖=
        ‖∫u in (0:ℝ)..T,Complex.exp (j*(u:ℂ))*w u*q u‖/2 := by
      rw [intervalIntegral.integral_div,norm_div]
      norm_num
    rw [he] at hb
    have hraw : ‖∫u in (0:ℝ)..T,Complex.exp (j*(u:ℂ))*w u*q u‖≤
        (Real.exp (a*π)*M)*(∫u in (0:ℝ)..T,‖w u‖) := by nlinarith only [hb]
    exact hraw.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by dsimp [C];ring))
  constructor
  · rw [plus_mode_integral hw hq hp]
    simpa only [add_sub_cancel_left] using bound (-k) hkn
  · rw [minus_mode_integral hw hq hp]
    have he : (q 0-p 0-(∫u in (0:ℝ)..T,Complex.exp (k*(u:ℂ))*w u*q u))-(q 0-p 0)=
        -(∫u in (0:ℝ)..T,Complex.exp (k*(u:ℂ))*w u*q u) := by ring
    rw [he,norm_neg]
    exact bound k hk

end RWZ.QNMFirstCorrection
