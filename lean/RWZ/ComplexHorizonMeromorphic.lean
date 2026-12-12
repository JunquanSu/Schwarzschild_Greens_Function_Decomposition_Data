import RWZ.ComplexHorizonPhysicalResidue

namespace RWZ
open Complex Filter Set Metric
open scoped Topology
set_option maxHeartbeats 800000

/-- Meromorphy of every polynomially weighted Euler sum. The actual
uniform regularized coefficient bound controls the weighted infinite sum;
this does not assume meromorphy of a differentiated physical solution. -/
theorem complex_horizon_euler_meromorphic (w : ℕ → ℂ) (N k : ℕ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) {q : ℂ} (hq : R*‖q‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusEulerSum w s k q) (-(N:ℂ)/2) := by
  let t : ℂ := -(N:ℂ)/2
  obtain ⟨P,hP,hb⟩ := physical_frobenius_regularized_uniform w N hw0 hN hC hR hw
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhdsWithin_iff.mp hb
  let U : Set ℂ := ball t (min δ (1/4))\{t}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUb (s : ℂ) (hs : s ∈ U) : ∀ m,
      ‖(s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m‖ ≤ P*R^m := by
    apply hδb
    exact ⟨mem_ball.mpr (lt_of_lt_of_le hs.1 (min_le_left _ _)),hs.2⟩
  have hclear (s : ℂ) (hs : s ∈ U) (m : ℕ) : (m:ℂ)+2*s ≠ 0 :=
    physical_frobenius_local_clearance N (lt_of_lt_of_le hs.1 (min_le_right _ _)) hs.2 m
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖R*‖q‖‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])).mul_left P
  have hd : DifferentiableOn ℂ
      (fun s => ∑' (m : ℕ), ((m:ℂ)^k*((s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m))*q^m) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hg
    · intro m s hs
      exact ((analyticAt_const.mul ((analyticAt_id.add analyticAt_const).mul
        (physical_frobenius_coeff_analytic w m s (fun j _ _ => hclear s hs j)))).mul
          analyticAt_const).differentiableAt.differentiableWithinAt
    · exact hU
    · intro m s hs
      rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
      calc
        _ ≤ (m:ℝ)^k*(P*R^m)*‖q‖^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hUb s hs m) (by positivity)) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  have heq : (fun s => ∑' (m : ℕ), ((m:ℂ)^k*((s+(N:ℂ)/2)*physicalFrobeniusCoeff w s m))*q^m) =
      (fun s => (s-t)*physicalFrobeniusEulerSum w s k q) := by
    ext s
    rw [physicalFrobeniusEulerSum,←tsum_mul_left]
    congr 1
    ext m
    dsimp [t]
    ring
  rw [heq] at hd
  have hneigh : U ∈ 𝓝[≠] t := by
    simpa only [U,Set.diff_eq_compl_inter] using
      inter_mem_nhdsWithin ({t}ᶜ) (ball_mem_nhds t (lt_min hδ (by norm_num)))
  have hd2 : ∀ᶠ s in 𝓝[≠] t,
      DifferentiableAt ℂ (fun s => (s-t)^2*physicalFrobeniusEulerSum w s k q) s := by
    filter_upwards [hneigh] with s hs
    have h := (hd.differentiableAt (hU.mem_nhds hs)).mul (differentiableAt_id.sub_const t)
    convert h using 1
    ext s
    simp only [id_eq]
    ring
  have hr := complex_horizon_euler_residue_limit w N k hw0 hN hC hR hw hq
  have hp : Tendsto (fun s : ℂ => s-t) (𝓝[≠] t) (𝓝 0) := by
    convert (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t using 1
    simp
  have hc : ContinuousAt (fun s => (s-t)^2*physicalFrobeniusEulerSum w s k q) t := by
    rw [ContinuousAt,←nhdsNE_sup_pure,tendsto_sup]
    refine ⟨?_,tendsto_pure_nhds _ _⟩
    have ht := hp.mul hr
    convert ht using 1
    · ext s
      dsimp [t]
      ring
    · simp
  refine ⟨2,?_⟩
  simpa only [smul_eq_mul] using
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd2 hc

theorem complex_horizon_frobenius_state_meromorphic (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    MeromorphicAt (fun s => physicalFrobeniusHorizonState w s X) (-(N:ℂ)/2) := by
  have h0 := complex_horizon_euler_meromorphic w N 0 hw0 hN hC hR hw hX
  have h1 := complex_horizon_euler_meromorphic w N 1 hw0 hN hC hR hw hX
  have hp : AnalyticAt ℂ (fun s : ℂ => Complex.exp (s*X)) (-(N:ℂ)/2) := by fun_prop
  exact hp.meromorphicAt.mul' (((MeromorphicAt.id _).mul' h0).add' h1)

theorem complex_horizon_meromorphic_pair {f g : ℂ → ℂ} {t : ℂ}
    (hf : MeromorphicAt f t) (hg : MeromorphicAt g t) :
    MeromorphicAt (fun s => (f s,g s)) t := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  have hs : AnalyticAt ℂ (fun s : ℂ => s-t) t := by fun_prop
  have hF := (hs.pow n).smul hm
  have hG := (hs.pow m).smul hn
  refine ⟨m+n,?_⟩
  convert hF.prod hG using 1
  ext s <;> simp only [Prod.smul_mk,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,smul_eq_mul,pow_add] <;> ring

theorem complex_horizon_frobenius_full_state_meromorphic (w : ℕ → ℂ) (N : ℕ) (X : ℂ)
    (hw0 : w 0 = 0) (hN : 0 < N) {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hw : ∀ j, ‖w j‖ ≤ C*R^j) (hX : R*‖-Complex.exp X‖ < 1) :
    MeromorphicAt (fun s => (physicalFrobeniusHorizon w s X,physicalFrobeniusHorizonState w s X))
      (-(N:ℂ)/2) := by
  exact complex_horizon_meromorphic_pair
    (physical_frobenius_horizon_meromorphic w N X hw0 hN hC hR hw hX)
    (complex_horizon_frobenius_state_meromorphic w N X hw0 hN hC hR hw hX)

/-- Final physical patch interface: ONE N-independent endpoint, actual
meromorphy of BOTH state rows, and their actual first-order residue limit,
for every gravitational multipole, parity, and positive resonance. -/
theorem physical_complex_horizon_complete_residue_patch (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ M : ℝ, M < 0 ∧ potentialMass (complexHorizonTailPotential (physicalPotential p ell) M) < 1/2 ∧
      ∀ N : ℕ, 0 < N → ∀ X < M,
        MeromorphicAt (fun s => (physicalFrobeniusHorizon (complexHorizonPhysicalCoeff p ell) s X,
          physicalFrobeniusHorizonState (complexHorizonPhysicalCoeff p ell) s X)) (-(N:ℂ)/2) ∧
        Tendsto (fun s : ℂ => ((s+(N:ℂ)/2)*physicalFrobeniusHorizon (complexHorizonPhysicalCoeff p ell) s X,
          (s+(N:ℂ)/2)*physicalFrobeniusHorizonState (complexHorizonPhysicalCoeff p ell) s X))
          (𝓝[≠] (-(N:ℂ)/2))
          (𝓝 (physicalSourceResidue (complexHorizonPhysicalCoeff p ell) N*complexHorizonIN
            (complexHorizonTailPotential (physicalPotential p ell) M) ((N:ℂ)/2) X,
            physicalSourceResidue (complexHorizonPhysicalCoeff p ell) N*deriv (complexHorizonIN
              (complexHorizonTailPotential (physicalPotential p ell) M) ((N:ℂ)/2)) X)) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,_⟩
  obtain ⟨hw0,C,R,hC,hR,hb,hsource⟩ := complex_horizon_physical_source_data p ell hell
  obtain ⟨M,hM,hm,hdom,hres⟩ := complex_horizon_fixed_patch_residues _ _ hi hc hw0 hC hR hb 0 hsource
  refine ⟨M,hM,hm,?_⟩
  intro N hN X hX
  exact ⟨complex_horizon_frobenius_full_state_meromorphic _ N X hw0 hN hC hR hb (hdom X hX),
    (hres N hN X hX).2⟩

end RWZ
