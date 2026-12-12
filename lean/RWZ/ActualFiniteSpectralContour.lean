import RWZ.ActualFiniteSpectralContourBromwich
import RWZ.ActualFiniteSpectralContourCut

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory Finset FrequencyContourMeromorphic
open scoped Topology BigOperators

/-- The other three outer physical edges, CLOCKWISE, with separate
lateral pieces at the lower-cut endpoint: right down, bottom right-to-left,
left up. No end segment or outer integral is discarded. -/
noncomputable def outerBoundary (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) : ℂ :=
  -hEdge (integrand p ell hell 1 T X Y) 1 0 P.R (-P.R)-
    I*vEdge (integrand p ell hell 1 T X Y) 1 P.R (-P.R) c-
    hEdge (integrand p ell hell (-1) T X Y) (-1) 0 P.R (-P.R)+
    I*vEdge (integrand p ell hell (-1) T X Y) (-1) P.R (-P.R) c

/-- COUNTERCLOCKWISE boundary chain of the origin and ALL excluded
finite-pole components. Holes may merge; every nonzero edge has a proved
actual analytic neighbor and genuine integrability. No shrinking or
vanishing assumption, no dropped AS pole or source-W denominator. -/
noncomputable def excludedLoops (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) : ℂ :=
  let x := xGrid P.ε P.R P.δ
  let y := yGrid P.ε P.R c P.δ
  exclusionBoundary (meshH (integrand p ell hell 1 T X Y) 1 x y)
    (meshV (integrand p ell hell 1 T X Y) 1 x y) (meshWeight P.F P.ε 1 x y) I 2 4+
  exclusionBoundary (meshH (integrand p ell hell (-1) T X Y) (-1) x y)
    (meshV (integrand p ell hell (-1) T X Y) (-1) x y) (meshWeight P.F P.ε (-1) x y) (-I) 2 4

/-- EXACT actual finite two-bank spectral Cauchy identity. The cut sign
is +i in the clockwise-boundary equation, hence -i/(2pi) when solving for
Bromwich. This is the actual full Green, not a spatial Stokes contour. -/
theorem actual_plan_spectral_identity (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+excludedLoops ell hell P p T X Y+
      I*remainingCut ell hell P p T X Y=0 := by
  let x := xGrid P.ε P.R P.δ
  let y := yGrid P.ε P.R c P.δ
  let fp := integrand p ell hell 1 T X Y
  let fm := integrand p ell hell (-1) T X Y
  have hp := actual_plan_joined_bank_identity ell hell P p (Or.inl rfl) T X Y
  have hm := actual_plan_joined_bank_identity ell hell P p (Or.inr rfl) T X Y
  dsimp only at hp hm
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  have htop := actual_paired_top_bromwich p ell hell c hc P.R T X Y
  have hcut : (∑ j ∈ range 5, meshWeight P.F P.ε 1 x y 0 j*meshV fp 1 x y 0 j)-
      (∑ j ∈ range 5, meshWeight P.F P.ε (-1) x y 0 j*meshV fm (-1) x y 0 j)=
      remainingCut ell hell P p T X Y := by
    simp_rw [←mesh_weight_axis P.F P.ε x y]
    simp only [meshV,xGrid]
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    exact actual_axis_jump_sum ell hell P p T X Y
  unfold outerBoundary excludedLoops
  dsimp only
  change (∑ j ∈ range 5, meshWeight P.F P.ε 1 x y 0 j*meshV fp 1 x y 0 j)-
    (∑ j ∈ range 5, meshWeight P.F P.ε (-1) x y 0 j*meshV fm (-1) x y 0 j)=_ at hcut
  linear_combination hp+hm-htop-I*hcut

/-- Final physical consumer: only ell>=2, positive Bromwich height and
the requested finite-radius lower bound are inputs. Automatic finite
exclusions retain all unknown interior/cut poles and the known AS pole.
The SAME geometry works for both parities and EVERY finite T,X,Y. -/
theorem actual_finite_spectral_identity (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) (M : ℝ) :
    ∃ P : ContourPlan ell hell c, M<P.R ∧ ∀ (p : Parity) (T X Y : ℝ),
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
        outerBoundary ell hell P p T X Y+excludedLoops ell hell P p T X Y+
        I*remainingCut ell hell P p T X Y=0 := by
  obtain ⟨P,hP⟩ := actual_contour_plan_exists ell hell c hc M
  exact ⟨P,hP,fun p T X Y => actual_plan_spectral_identity ell hell c hc P p T X Y⟩

theorem every_possible_point_retained (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) {k : ℂ} (hk : k∈outerBox P.R c) (hp : AllPossible ell hell k) :
    k∈originBox P.ε ∨ k∈P.F := by
  by_cases ho : k∈originBox P.ε
  · exact Or.inl ho
  · exact Or.inr ((P.exact_set k).mpr ⟨hk,ho,hp⟩)

/-- The finite AS point is explicitly in the automatic finite set,
outside the positive origin cutout; it is never silently discarded. -/
theorem actual_AS_in_finite_set (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) :
    -I*(darbouxGamma (multipoleL ell):ℂ)∈P.F := by
  let γ := darbouxGamma (multipoleL ell)
  let k : ℂ := -I*(γ:ℂ)
  have hγ : 0<γ := special_gamma_positive (multipole_L_bound ell hell)
  have hcomp : k.re=0 ∧ k.im= -γ := by simp [k,Complex.mul_re,Complex.mul_im]
  have hp : AllPossible ell hell k := by
    apply possible_mem_all .polar ell hell (Or.inl rfl) (by simp [hcomp.1])
    right
    refine ⟨by rw [hcomp.2]; linarith,Or.inr ⟨hcomp.1,?_⟩⟩
    simpa [hcomp.2,γ] using actual_AS_retained .polar ell hell 1
  apply (P.exact_set k).mpr
  refine ⟨?_,?_,hp⟩
  · change k.re∈Set.Icc (-P.R) P.R ∧ k.im∈Set.Icc (-P.R) c
    rw [hcomp.1,hcomp.2]
    refine ⟨⟨by linarith [P.R_pos],P.R_pos.le⟩,⟨?_,?_⟩⟩
    · linarith [P.gamma_R]
    · have hc : 0<c := P.ε_pos.trans P.ε_c
      linarith
  · intro ho
    have hi := ho.2
    rw [hcomp.2,abs_neg,abs_of_pos hγ] at hi
    exact (not_lt_of_ge P.ε_gamma.le) hi

end RWZ.ActualFiniteSpectralContour
