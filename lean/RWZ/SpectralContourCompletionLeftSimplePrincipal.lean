import RWZ.SpectralContourCompletionLeftReflected
import RWZ.SpectralContourPolePrincipal
import Mathlib.Analysis.Complex.RemovableSingularity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

/-- A true finite first-factor limit constructs the analytic simple
principal subtraction, allowing r=0. The numerator is explicitly filled
at a before analytic division; raw assigned centers remain untouched. -/
theorem left_simple_principal_removal {f : ℂ→ℂ} {a r : ℂ}
    (hf : MeromorphicAt f a)
    (hr : Tendsto (fun z : ℂ=>(z-a)*f z) (𝓝[≠] a) (𝓝 r)) :
    ∃ H : ℂ→ℂ,AnalyticAt ℂ H a ∧ ∀z : ℂ,z≠a → f z=r/(z-a)+H z := by
  classical
  obtain ⟨m,hm⟩ := hf
  let A := fun z : ℂ=>(z-a)^m*f z
  have hA : AnalyticAt ℂ A a := by simpa only [smul_eq_mul] using hm
  let B := Function.update (fun z : ℂ=>(z-a)*f z) a r
  have hBc : ContinuousAt B a := continuousAt_update_same.mpr hr
  have hBd : ∀ᶠ z in 𝓝[≠] a,DifferentiableAt ℂ B z := by
    filter_upwards [hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    have hQ : AnalyticAt ℂ (fun w : ℂ=>(w-a)*A w/(w-a)^m) z :=
      ((analyticAt_id.sub analyticAt_const).mul hz).div
        ((analyticAt_id.sub analyticAt_const).pow m) (pow_ne_zero m (sub_ne_zero.mpr hza))
    have he : (fun w : ℂ=>(w-a)*A w/(w-a)^m)=ᶠ[𝓝 z] B := by
      filter_upwards [isOpen_ne.mem_nhds hza] with w hwa
      dsimp only [A,B]
      rw [Function.update_of_ne hwa]
      field_simp [sub_ne_zero.mpr hwa]
      ring
    exact (hQ.congr he).differentiableAt
  have hB : AnalyticAt ℂ B a :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hBd hBc
  let H := SpectralContourPole.taylorTail B a 1
  refine ⟨H,SpectralContourPole.taylorTail_analytic hB 1,?_⟩
  intro z hz
  have hdiv := SpectralContourPole.finite_taylor_division B a 1 z
  simp only [Finset.sum_range_one,pow_zero,pow_one,mul_one] at hdiv
  change B z=B a+(z-a)*H z at hdiv
  have hBa : B a=r := by simp [B]
  have hBz : B z=(z-a)*f z := by simp only [B,Function.update_of_ne hz]
  rw [hBa,hBz] at hdiv
  field_simp [sub_ne_zero.mpr hz]
  linear_combination hdiv

/-- Actual ALL-N lower direct principal coefficient and analytic
remainder, directly consuming physical source meromorphy and residue. -/
theorem actual_left_direct_simple_principal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (N : ℕ) (hN : 0<N) :
    ∃ H : ℂ→ℂ,AnalyticAt ℂ H (leftPole (-1) N) ∧
      ∀k : ℂ,k≠leftPole (-1) N →
        leftDirectIntegrand p ell hell T X Y k=
          ((Real.exp (-(N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y)/(k-leftPole (-1) N)+H k :=
  left_simple_principal_removal (actual_left_direct_meromorphic p ell hell T X Y _)
    (actual_left_direct_lattice_residues p ell hell T X Y N hN).2

theorem actual_left_reflected_simple_principal (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (N : ℕ) (hN : 0<N) :
    ∃ H : ℂ→ℂ,AnalyticAt ℂ H (leftPole 1 N) ∧
      ∀k : ℂ,k≠leftPole 1 N →
        leftReflectedGerm p ell hell T X Y k=
          (-((Real.exp ((N:ℝ)*T/2):ℂ)*horizonModeResidueProduct p ell N X Y))/(k-leftPole 1 N)+H k := by
  have hi : 0<(leftPole 1 N).im := by
    simp only [leftPole,Complex.ofReal_one,one_mul,mul_im,I_re,I_im,
      zero_mul,one_mul,zero_add,Complex.div_ofNat_re,Complex.natCast_re]
    exact_mod_cast (half_pos (show (0:ℝ)<(N:ℝ) by exact_mod_cast hN))
  exact left_simple_principal_removal (actual_left_reflected_upper_meromorphic p ell hell T X Y hi)
    (actual_left_reflected_upper_residue p ell hell T X Y N hN)

end RWZ.SpectralContourCompletion
