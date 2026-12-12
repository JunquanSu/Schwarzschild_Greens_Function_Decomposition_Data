import RWZ.PhysicalIncidenceProjectorBanks
import RWZ.NIAHighFrequencyModel

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

/-- Conjugate-product normalization. This definition makes no assertion that
an assigned raw resonant quotient equals the removable physical value. -/
noncomputable def gapDensity (q ν : ℝ) (hX hY A : ℂ) : ℂ :=
  (q:ℂ)*hX*conj hY/(4*(Real.pi:ℂ)*(ν:ℂ)*((‖A‖^2:ℝ):ℂ))

theorem gap_density_gauge {f : ℂ} (hf : f≠0) (q ν : ℝ) (hX hY A : ℂ) :
    gapDensity q ν (f*hX) (f*hY) (f*A)=gapDensity q ν hX hY A := by
  by_cases ha : A=0
  · simp [gapDensity,ha]
  by_cases hn : ν=0
  · simp [gapDensity,hn]
  have hnf : ‖f‖≠0 := norm_ne_zero_iff.mpr hf
  have hna : ‖A‖≠0 := norm_ne_zero_iff.mpr ha
  unfold gapDensity
  rw [map_mul,norm_mul,mul_pow]
  push_cast
  have he : f*conj f=(‖f‖:ℂ)^2 := Complex.mul_conj' f
  field_simp [Complex.ofReal_ne_zero.mpr hn,Complex.ofReal_ne_zero.mpr hnf,
    Complex.ofReal_ne_zero.mpr hna,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  linear_combination (4*(Real.pi:ℂ)*(ν:ℂ)*(‖A‖:ℂ)^2*(q:ℂ)*hX*conj hY)*he

noncomputable def regularDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (a R ν X Y : ℝ) : ℂ :=
  gapDensity (niaStrengthReal p ell ν) ν
    (PhysicalIncidenceProjector.hatState p ell hell R X (-(ν:ℂ))).1
    (PhysicalIncidenceProjector.hatState p ell hell R Y (-(ν:ℂ))).1
    (PhysicalIncidenceProjector.hatA p ell hell a R 1 (-(ν:ℂ)))

theorem raw_gap_density_eq_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : 0<ν) (hA : PhysicalIncidence.Ainc p ell hell 1 (-(ν:ℂ))≠0)
    (X Y : ℝ) :
    gapDensity (niaStrengthReal p ell ν) ν
      ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X)
      ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y)
      (PhysicalIncidence.Ainc p ell hell 1 (-(ν:ℂ)))=
        (niaRealDensity p ell hell ν X Y:ℂ) := by
  have hs : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hW := PhysicalIncidence.fullW_eq_incidence p ell hell 1 hs
  have hr (Z : ℝ) :
      (((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Z).re:ℂ)=
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Z := by
    have hh := (nia_density_horizon_real p ell hell (-ν) Z).1
    rw [Complex.ofReal_neg] at hh
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hh
      simp only [Complex.conj_im,Complex.ofReal_im] at hi ⊢
      linarith
  have hconj := (nia_density_horizon_real p ell hell (-ν) Y).1
  rw [Complex.ofReal_neg] at hconj
  unfold gapDensity niaRealDensity
  rw [hconj,hW,norm_mul]
  have hn : ‖(-2:ℂ)*(-(ν:ℂ))‖=2*ν := by
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
  rw [hn]
  push_cast
  rw [hr X,hr Y]
  field_simp [Complex.ofReal_ne_zero.mpr hν.ne',
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA),
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- Exact ordinary-frequency physical dictionary. The nonzero regularized
incidence implies every cancellation used here; no sine lower bound. -/
theorem regular_density_ordinary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R ν : ℝ} (ha : 0<a)
    (hR : PhysicalIncidenceProjector.threshold p ell a≤R) (hν : 0<ν)
    (hs : -(ν:ℂ)∈closedBall (-(R:ℂ)) a)
    (hreg : HorizonNonresonant (-(ν:ℂ)))
    (hA : PhysicalIncidenceProjector.hatA p ell hell a R 1 (-(ν:ℂ))≠0)
    (X Y : ℝ) :
    regularDensity p ell hell a R ν X Y=(niaRealDensity p ell hell ν X Y:ℂ) ∧
    regularDensity p ell hell a R ν X Y=
      niaGreenJump p ell hell ν X Y/(2*(Real.pi:ℂ)*Complex.I) := by
  have hd : 0≤(ExteriorJost.damping (-(ν:ℂ)) 1).re := by
    rw [←Complex.ofReal_neg,RightJost.real_parameter_damping]
  have haa := PhysicalIncidenceProjector.hatA_ordinary_overlap p ell hell ha hR
    (Or.inl rfl) hs hreg hd
  have hf : PhysicalIncidenceProjector.factor (-(ν:ℂ))≠0 := by
    intro he
    apply hA
    rw [haa,he,zero_mul]
  have hai : PhysicalIncidence.Ainc p ell hell 1 (-(ν:ℂ))≠0 := by
    intro he
    apply hA
    rw [haa,he,mul_zero]
  have hh (Z : ℝ) : (PhysicalIncidenceProjector.hatState p ell hell R Z (-(ν:ℂ))).1=
      PhysicalIncidenceProjector.factor (-(ν:ℂ))*
        (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Z := by
    rw [PhysicalIncidenceProjector.hatState_ordinary p ell hell ha hR hs hreg Z]
    rfl
  have he : regularDensity p ell hell a R ν X Y=(niaRealDensity p ell hell ν X Y:ℂ) := by
    unfold regularDensity
    rw [hh X,hh Y,haa,gap_density_gauge hf]
    exact raw_gap_density_eq_real p ell hell hν hai X Y
  refine ⟨he,he.trans ?_⟩
  exact (nia_density_real_formula p ell hell hν hreg
    (fun he => hai ((PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell 1
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))).mpr he)) X Y).symm

end RWZ.NIAHighFrequency
