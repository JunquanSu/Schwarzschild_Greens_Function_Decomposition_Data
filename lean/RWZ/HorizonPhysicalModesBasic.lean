import RWZ.HorizonCauchyResidue
import RWZ.ComplexHorizonReal
import RWZ.Boundary
import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Real Filter MeasureTheory
open scoped Topology

/-- Actual source-coordinate Frobenius obstruction, not a Green quotient. -/
noncomputable def horizonModeCoefficient (p : Parity) (ell N : ℕ) : ℂ :=
  match p with
  | .axial => physicalSourceResidue (physicalRWCoeff (multipoleL ell)) N
  | .polar => physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) N

noncomputable def horizonModeKappa (p : Parity) : ℂ :=
  match p with
  | .axial => (1/(2*π):ℂ)
  | .polar => -(1/(2*π):ℂ)

theorem horizon_mode_kappa_norm (p : Parity) :
    ‖horizonModeKappa p‖ = 1/(2*π) := by
  cases p <;> simp [horizonModeKappa, norm_div, Real.norm_of_nonneg pi_pos.le]

theorem horizon_mode_kappa_pos (p : Parity) : 0 < ‖horizonModeKappa p‖ := by
  rw [horizon_mode_kappa_norm]; positivity

/-- Uniform in every integer N>=2, with a constant fixed for this ell. -/
theorem horizon_mode_coefficient_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖horizonModeCoefficient p ell N-(-1:ℂ)^N*horizonModeKappa p‖ ≤ K/sqrt (N:ℝ) := by
  have hL := multipole_L_bound ell hell
  cases p with
  | axial =>
    simpa [horizonModeCoefficient,horizonModeKappa,div_eq_mul_inv,mul_assoc] using
      horizon_physical_rw_signed_residue_bound (multipoleL ell)
  | polar =>
    have hlam : 0 < (multipoleL ell-2)/2 := by linarith
    simpa [horizonModeCoefficient,horizonModeKappa,sub_neg_eq_add,div_eq_mul_inv,mul_assoc] using
      horizon_physical_zerilli_signed_residue_bound hlam

theorem horizon_mode_lambda_bound (ell : ℕ) (hell : 2 ≤ ell) :
    2 ≤ (multipoleL ell-2)/2 := by
  have hL := multipole_L_bound ell hell
  linarith

/-- The propagated physical family. The explicit polar domain check only
totalizes the wrapper outside ell>=2; every physical theorem proves that
check. At a positive index its value is canonical even without Q<N/2. -/
noncomputable def horizonModeCanonical (p : Parity) (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  match p with
  | .axial => physicalRWCanonicalHorizon (multipoleL ell) s X
  | .polar => if hlam : 2 ≤ (multipoleL ell-2)/2 then
      physicalZerilliCanonicalHorizon ((multipoleL ell-2)/2) hlam s X else 0

/-- The actual canonical positive-axis radial function in s=-ik, including
the finite true prefix. A raw Neumann tsum is not used at low N. -/
noncomputable def horizonModeRadial (p : Parity) (ell N : ℕ) (X : ℝ) : ℂ :=
  horizonModeCanonical p ell ((N:ℂ)/2) X

/-- Both unit boundary-state rows of the actual physical canonical solution,
for the whole positive half-plane and without a potential-mass hypothesis. -/
theorem horizon_mode_canonical_unit_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun X => horizonModeCanonical p ell s X/Complex.exp (s*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (horizonModeCanonical p ell s) X/(s*Complex.exp (s*(X:ℂ))))
      atBot (𝓝 1) := by
  cases p with
  | axial => exact canonical_horizon_unit_state (physicalRWExpansion (multipoleL ell)) s hs
  | polar =>
    have hlam := horizon_mode_lambda_bound ell hell
    have he : horizonModeCanonical .polar ell s =
        physicalZerilliCanonicalHorizon ((multipoleL ell-2)/2) hlam s := by
      funext X
      simp only [horizonModeCanonical,dif_pos hlam]
    rw [he]
    exact canonical_horizon_unit_state (physicalZerilliExpansion ((multipoleL ell-2)/2) hlam) s hs

/-- Every actual positive lattice index has both physical boundary rows;
the finite prefix is not assigned by a potentially nonconvergent Neumann sum. -/
theorem horizon_mode_radial_unit_state (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N) :
    Tendsto (fun X => horizonModeRadial p ell N X/Complex.exp ((N:ℂ)/2*(X:ℂ)))
      atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (horizonModeRadial p ell N) X/
      ((N:ℂ)/2*Complex.exp ((N:ℂ)/2*(X:ℂ)))) atBot (𝓝 1) := by
  apply horizon_mode_canonical_unit_state p ell hell
  simp only [Complex.div_ofNat_re,Complex.natCast_re]
  positivity

theorem horizon_mode_radial_axial (ell N : ℕ) (X : ℝ) :
    horizonModeRadial .axial ell N X =
      physicalRWCanonicalHorizon (multipoleL ell) ((N:ℂ)/2) X := rfl

theorem horizon_mode_radial_polar (ell : ℕ) (hell : 2 ≤ ell) (N : ℕ) (X : ℝ) :
    horizonModeRadial .polar ell N X =
      physicalZerilliCanonicalHorizon ((multipoleL ell-2)/2)
        (horizon_mode_lambda_bound ell hell) ((N:ℂ)/2) X := by
  simp only [horizonModeRadial,horizonModeCanonical,dif_pos (horizon_mode_lambda_bound ell hell)]

/-- Agreement is used only where the raw Volterra construction is proved.
The canonical family itself has no mass cutoff in the positive half-plane. -/
theorem horizon_mode_canonical_volterra (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hs : 0 < s.re)
    (hsmall : potentialMass (physicalPotential p ell) < ‖s‖) (X : ℝ) :
    horizonModeCanonical p ell s X = complexHorizonIN (physicalPotential p ell) s X := by
  cases p with
  | axial =>
    exact congrFun (canonical_horizon_volterra (physicalRWExpansion (multipoleL ell))
      (physical_rw_integrable (multipole_L_bound ell hell)) s hs hsmall) X
  | polar =>
    have hlam := horizon_mode_lambda_bound ell hell
    simp only [horizonModeCanonical,dif_pos hlam]
    exact congrFun (canonical_horizon_volterra
      (physicalZerilliExpansion ((multipoleL ell-2)/2) hlam)
      (physical_zerilli_integrable hlam) s hs hsmall) X

theorem horizon_mode_radial_volterra (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N)
    (hlarge : potentialMass (physicalPotential p ell) < (N:ℝ)/2) (X : ℝ) :
    horizonModeRadial p ell N X =
      complexHorizonIN (physicalPotential p ell) ((N:ℂ)/2) X := by
  apply horizon_mode_canonical_volterra p ell hell
  · simp only [Complex.div_ofNat_re,Complex.natCast_re]
    positivity
  · simpa [norm_div] using hlarge

/-- Equality for the whole eventual integer tail, uniformly in the real point.
The finitely many remaining values retain their canonical definition. -/
theorem horizon_mode_radial_eventually_volterra (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, horizonModeRadial p ell N X =
      complexHorizonIN (physicalPotential p ell) ((N:ℂ)/2) X := by
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ))
    atTop atTop).eventually_gt_atTop (max 0 (2*potentialMass (physicalPotential p ell)))]
    with N hN
  have hn : (0:ℝ) < (N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hl := lt_of_le_of_lt (le_max_right _ _) hN
  exact horizon_mode_radial_volterra p ell hell N (by exact_mod_cast hn) (by linarith)

/-- Explicit product carrying the paper's i/N frequency-residue normalization.
No equality with a global Green quotient is asserted by this definition. -/
noncomputable def horizonModeResidueProduct (p : Parity) (ell N : ℕ) (X Y : ℝ) : ℂ :=
  Complex.I*horizonModeCoefficient p ell N/(N:ℂ)*
    horizonModeRadial p ell N X*horizonModeRadial p ell N Y

/-- eps=+1 is upper-reflected, eps=-1 is lower-direct (paper hterms).
Multiplication by -i includes the lower clockwise factor, or the upper
counterclockwise factor together with g_L^+=-g_L^- at the generic pole. -/
noncomputable def horizonPhysicalMode (p : Parity) (ell N : ℕ)
    (X Y eps T : ℝ) : ℂ :=
  (-Complex.I)*horizonModeResidueProduct p ell N X Y*
    (exp ((N:ℝ)*eps*T/2):ℂ)

theorem horizon_mode_frequency_coordinates (N : ℕ) :
    -Complex.I*(Complex.I*(N:ℂ)/2) = (N:ℂ)/2 ∧
    -Complex.I*(-Complex.I*(N:ℂ)/2) = -(N:ℂ)/2 := by
  constructor <;> calc
    _ = _ := by ring_nf; simp; ring

theorem horizon_mode_orientation_algebra (a : ℂ) :
    (-Complex.I)*(Complex.I*a) = a ∧ Complex.I*(-Complex.I*a) = a := by
  constructor <;> calc
    _ = _ := by rw [← mul_assoc]; simp

/-- Fixed mass rescaling k=2M*omega and Gtilde=2M*g cancels in residues.
This is the exact scalar Jacobian, not a quotient-pole assertion. -/
theorem horizon_mode_frequency_scale {M : ℝ} (hM : M ≠ 0) (a : ℂ) :
    (2*(M:ℂ))*a/(2*(M:ℂ)) = a := by
  have h : (2*(M:ℂ)) ≠ 0 := by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hM)
  field_simp

theorem horizon_mode_radial_real (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N)
    (hlarge : potentialMass (physicalPotential p ell) < (N:ℝ)/2) (X : ℝ) :
    horizonModeRadial p ell N X =
      (exp ((N:ℝ)*X/2)*horizonEnvelope (physicalPotential p ell) (N:ℝ) X : ℝ) := by
  rcases physical_potential_properties p ell hell with ⟨hc,hi,hp⟩
  have hn : (0:ℝ) < (N:ℝ)/2 := by positivity
  have he := congrFun (complex_horizon_real_jost hn hi hc (fun u => (hp u).le) hlarge) X
  rw [show 2*((N:ℝ)/2) = (N:ℝ) by ring] at he
  rw [horizon_mode_radial_volterra p ell hell N hN hlarge X]
  simpa only [horizonIN,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using he

noncomputable def horizonModeAmplitude (p : Parity) (ell N : ℕ) (X Y : ℝ) : ℂ :=
  horizonModeCoefficient p ell N*
    (horizonEnvelope (physicalPotential p ell) (N:ℝ) X*
      horizonEnvelope (physicalPotential p ell) (N:ℝ) Y : ℝ)

theorem horizon_physical_mode_reduction (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (N : ℕ) (hN : 0 < N)
    (hlarge : potentialMass (physicalPotential p ell) < (N:ℝ)/2)
    (X Y eps T : ℝ) :
    horizonPhysicalMode p ell N X Y eps T =
      horizonModeAmplitude p ell N X Y/(N:ℂ)*
        (exp ((N:ℝ)*(X+Y+eps*T)/2):ℂ) := by
  rw [horizonPhysicalMode,horizonModeResidueProduct,
    horizon_mode_radial_real p ell hell N hN hlarge X,
    horizon_mode_radial_real p ell hell N hN hlarge Y]
  have he : exp ((N:ℝ)*(X+Y+eps*T)/2) =
      exp ((N:ℝ)*X/2)*exp ((N:ℝ)*Y/2)*exp ((N:ℝ)*eps*T/2) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  rw [he]
  simp only [Complex.ofReal_mul,horizonModeAmplitude]
  have hI : (-Complex.I)*Complex.I = 1 := by simp
  calc
    _ = ((-Complex.I)*Complex.I)*
      (horizonModeCoefficient p ell N/(N:ℂ)*
        (exp ((N:ℝ)*X/2):ℂ)*(horizonEnvelope (physicalPotential p ell) (N:ℝ) X:ℂ)*
        (exp ((N:ℝ)*Y/2):ℂ)*(horizonEnvelope (physicalPotential p ell) (N:ℝ) Y:ℂ)*
        (exp ((N:ℝ)*eps*T/2):ℂ)) := by ring
    _ = _ := by rw [hI]; ring

end RWZ
