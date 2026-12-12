import RWZ.NIAHighFrequencyRW
import RWZ.DarbouxKernel
import RWZ.SpecialFrequencyFullKernelAnalytic

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel ExteriorJost
open scoped Topology ComplexConjugate

/-- Actual canonical Darboux identity on BOTH genuine strict banks,
GENERAL fixed ell>=2. UHP unit-state uniqueness supplies the initial open
identity; the actual canonical analytic families supply continuation. -/
theorem actual_incoming_darboux_strict (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) {s : ℂ} (hd : s∈rayDampingDomain σ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*(ContinuedUP.incoming .polar ell hell s).value X=
      deriv (ContinuedUP.incoming .axial ell hell s).value X+
        physicalDarbouxU (multipoleL ell) X*(ContinuedUP.incoming .axial ell hell s).value X := by
  let R := horizonUpperModesExpansion .axial ell hell
  let Z := horizonUpperModesExpansion .polar ell hell
  have hRa : AnalyticOnNhd ℂ (fun s => canonicalHorizon R s X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic R X σ hs).1
  have hRp : AnalyticOnNhd ℂ (fun s => deriv (canonicalHorizon R s) X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic R X σ hs).2
  have hZa : AnalyticOnNhd ℂ (fun s => canonicalHorizon Z s X) (rayDampingDomain σ) :=
    fun s hs => (full_kernel_canonical_rows_analytic Z X σ hs).1
  apply exterior_parity_identity hσ
    (fun t ht => (analyticAt_const.add analyticAt_id).mul (hZa t ht))
    (fun t ht => (hRp t ht).add (analyticAt_const.mul (hRa t ht))) _ hd
  intro t ht htr
  have hL := multipole_L_bound ell hell
  have hγ : 0<darbouxGamma (multipoleL ell) := exterior_parity_gamma_positive ell hell
  have hn : (darbouxGamma (multipoleL ell):ℂ)+t≠0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hr
    linarith
  have he := congrFun (physical_canonical_in_parity hL t htr) X
  have hv := (div_eq_iff hn).mp he
  change ((darbouxGamma (multipoleL ell):ℂ)+t)*
    physicalZerilliCanonicalHorizon ((multipoleL ell-2)/2) (by linarith) t X=
      deriv (physicalRWCanonicalHorizon (multipoleL ell) t) X+
        physicalDarbouxU (multipoleL ell) X*physicalRWCanonicalHorizon (multipoleL ell) t X
  dsimp only [darbouxWave] at hv
  exact (mul_comm _ _).trans hv.symm

theorem normalized_hx_analytic_disk (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R) (X : ℝ) :
    AnalyticOnNhd ℂ (normalizedHX p ell hell R X) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hm : AnalyticAt ℂ horizonFloquetMultiplier s := by unfold horizonFloquetMultiplier;fun_prop
  have hp : AnalyticAt ℂ normalizingPhase s :=
    hm.div analyticAt_const (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hh := PhysicalIncidenceProjector.hatState_analytic_disk p ell hell ha hR X s hs
  have hv := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (PhysicalIncidenceProjector.hatState p ell hell R X s)).comp
    (f:=fun t : ℂ => PhysicalIncidenceProjector.hatState p ell hell R X t) hh
  exact hp.mul hv

theorem normalized_h_darboux_overlap (ell : ℕ) (hell : 2≤ell)
    {a R σ : ℝ} {s : ℂ} (ha : 0<a)
    (hr : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    (hz : PhysicalIncidenceProjector.threshold .polar ell a≤R)
    (hσ : σ=1 ∨ σ= -1) (hs : s∈closedBall (-(R:ℂ)) a)
    (hd : s∈rayDampingDomain σ) (X : ℝ) :
    ((darbouxGamma (multipoleL ell):ℂ)+s)*normalizedH .polar ell hell R X s=
      normalizedHX .axial ell hell R X s+
        physicalDarbouxU (multipoleL ell) X*normalizedH .axial ell hell R X s := by
  have hn := full_kernel_bank_nonresonant hd
  have he := actual_incoming_darboux_strict ell hell hσ X hd
  unfold normalizedH normalizedHX
  rw [PhysicalIncidenceProjector.hatState_ordinary .polar ell hell ha hz hs hn X,
    PhysicalIncidenceProjector.hatState_ordinary .axial ell hell ha hr hs hn X]
  change ((darbouxGamma (multipoleL ell):ℂ)+s)*
      (normalizingPhase s*(PhysicalIncidenceProjector.factor s*(ContinuedUP.incoming .polar ell hell s).value X))=
    normalizingPhase s*(PhysicalIncidenceProjector.factor s*deriv (ContinuedUP.incoming .axial ell hell s).value X)+
      physicalDarbouxU (multipoleL ell) X*
        (normalizingPhase s*(PhysicalIncidenceProjector.factor s*(ContinuedUP.incoming .axial ell hell s).value X))
  linear_combination normalizingPhase s*PhysicalIncidenceProjector.factor s*he

/-- Exact ACTUAL gap-free Darboux identity on the WHOLE fixed frequency
disk, lattice included. No ordinary-value substitution at the lattice and
no division by the algebraically special factor is used. -/
theorem normalized_h_darboux_disk (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a)
    (hr : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    (hz : PhysicalIncidenceProjector.threshold .polar ell a≤R) (X : ℝ) :
    EqOn (fun s => ((darbouxGamma (multipoleL ell):ℂ)+s)*normalizedH .polar ell hell R X s)
      (fun s => normalizedHX .axial ell hell R X s+
        physicalDarbouxU (multipoleL ell) X*normalizedH .axial ell hell R X s)
      (closedBall (-(R:ℂ)) a) := by
  have hZ := normalized_h_analytic_disk .polar ell hell ha hz X
  have hR := normalized_h_analytic_disk .axial ell hell ha hr X
  have hD := normalized_hx_analytic_disk .axial ell hell ha hr X
  have hl : AnalyticOnNhd ℂ
      (fun s => ((darbouxGamma (multipoleL ell):ℂ)+s)*normalizedH .polar ell hell R X s)
      (closedBall (-(R:ℂ)) a) := fun s hs => (analyticAt_const.add analyticAt_id).mul (hZ s hs)
  have hh : AnalyticOnNhd ℂ (fun s => normalizedHX .axial ell hell R X s+
      physicalDarbouxU (multipoleL ell) X*normalizedH .axial ell hell R X s)
      (closedBall (-(R:ℂ)) a) := fun s hs => (hD s hs).add (analyticAt_const.mul (hR s hs))
  let z : ℂ := -(R:ℂ)+Complex.I*((a/2:ℝ):ℂ)
  have hzb : z∈ball (-(R:ℂ)) a := by
    rw [mem_ball,dist_eq_norm]
    simp only [z,add_sub_cancel_left,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos ha)]
    linarith
  have hzi : 0<z.im := by dsimp [z];simp;linarith
  apply hl.eqOn_of_preconnected_of_eventuallyEq hh (convex_closedBall _ _).isPreconnected
    (ball_subset_closedBall hzb)
  filter_upwards [isOpen_ball.mem_nhds hzb,
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzi] with s hs hi
  have hd : s∈rayDampingDomain (-1) := by simpa [rayDampingDomain,damping,speed,Complex.mul_re] using hi
  exact normalized_h_darboux_overlap ell hell ha hr hz (Or.inr rfl) (ball_subset_closedBall hs) hd X

end RWZ.NIAHighFrequency
