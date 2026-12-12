import RWZ.RightPIAStrengthContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex MeasureTheory
open scoped Topology

theorem pia_up_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℝ} (hX : 0 < X) :
    ContinuousOn (fun ν : ℝ => value p ell 1 (ν:ℂ) X) (Ioi 0) := by
  have hm : MapsTo (fun ν : ℝ => (ν:ℂ)) (Ioi 0) (closedRayDamping 1) := by
    simpa only [Complex.ofReal_one,one_mul] using pia_real_parameter_maps 1 1 one_ne_zero
  have hc := (outgoing_closed_parameter_continuous p ell hell hX (Or.inl rfl) 0).1
  apply (hc.comp (by fun_prop : ContinuousOn (fun ν : ℝ => (ν:ℂ)) (Ioi 0)) hm).congr
  intro ν _
  exact value_eq_outgoing p ell 1 (ν:ℂ) X

theorem pia_up_real_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X : ℝ} (hν : 1 ≤ ν) (hX : 0 < X) :
    ‖value p ell 1 (ν:ℂ) X‖ ≤
      Real.exp (potentialMass (physicalPotential p ell))*Real.exp (-ν*X) := by
  have hνp : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hs : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνp.ne'
  have he := (physical_up_state p ell hell (σ:=1) (s:=(ν:ℂ)) (Or.inl rfl) hνp
    (by rw [real_parameter_damping]) hX).1
  rw [he]
  change ‖complexHorizonIN (reflectedPotential (physicalPotential p ell)) (ν:ℂ) (-X)‖ ≤ _
  have hF := Volt.envelope_uniform_bound (s:=(ν:ℂ)) hνp.le hs
    (reflectedPotential_integrable (physical_potential_properties p ell hell).2.1)
    ((physical_potential_properties p ell hell).1.comp continuous_neg) (-X)
  rw [reflectedPotential_mass,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hνp] at hF
  have hQ : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg (fun t => abs_nonneg _)
  have hcost : potentialMass (physicalPotential p ell)/ν ≤ potentialMass (physicalPotential p ell) :=
    (div_le_iff₀ hνp).mpr (by nlinarith only [hQ,hν])
  have hEnv := hF.trans (Real.exp_le_exp.mpr hcost)
  unfold complexHorizonIN
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] 
  calc
    _ ≤ Real.exp (ν*(-X))*Real.exp (potentialMass (physicalPotential p ell)) :=
      mul_le_mul_of_nonneg_left hEnv (Real.exp_pos _).le
    _ = _ := by rw [mul_comm]; congr 2; ring

noncomputable def piaCutDensity (p : Parity) (ell : ℕ) (ν X Y T : ℝ) : ℂ :=
  Complex.exp ((ν:ℂ)*(T:ℂ)) *
    (directSplit p ell 1 (ν:ℂ) X Y-directSplit p ell (-1) (ν:ℂ) X Y)

theorem pia_density_factor (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {ν X Y : ℝ} (hν : 0 < ν) (hX : 0 < X) (hY : 0 < Y) (T : ℝ) :
    piaCutDensity p ell ν X Y T = Complex.exp ((ν:ℂ)*(T:ℂ))*
      (piaStrength p ell ν*value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y/(-2*(ν:ℂ))) := by
  unfold piaCutDensity
  rw [pia_direct_discontinuity p ell hell hν hX hY]

theorem pia_density_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (T : ℝ) :
    ContinuousOn (fun ν => piaCutDensity p ell ν X Y T) (Ioi 0) := by
  have hn : ContinuousOn (fun ν : ℝ =>
      piaStrength p ell ν*value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y) (Ioi 0) :=
    ((pia_strength_continuous p ell hell).mul (pia_up_continuous p ell hell hX)).mul
      (pia_up_continuous p ell hell hY)
  have hd : ContinuousOn (fun ν : ℝ =>
      piaStrength p ell ν*value p ell 1 (ν:ℂ) X*value p ell 1 (ν:ℂ) Y/(-2*(ν:ℂ))) (Ioi 0) := by
    apply hn.div (by fun_prop)
    intro ν hν
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hν.ne')
  apply ((by fun_prop : ContinuousOn (fun ν : ℝ => Complex.exp ((ν:ℂ)*(T:ℂ))) (Ioi 0)).mul hd).congr
  intro ν hν
  exact pia_density_factor p ell hell hν hX hY T

theorem pia_density_high_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ T : ℝ,
      ‖piaCutDensity p ell ν X Y T‖ ≤ C*Real.exp ((T-(X+Y))*ν)/ν := by
  obtain ⟨Q,hQ,hq⟩ := pia_strength_uniform_bound p ell hell
  let E := Real.exp (potentialMass (physicalPotential p ell))
  let C := Q*E^2/2
  refine ⟨C,by dsimp [C,E]; positivity,?_⟩
  intro ν hν T
  have hνp : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hUx := pia_up_real_bound p ell hell hν hX
  have hUy := pia_up_real_bound p ell hell hν hY
  rw [pia_density_factor p ell hell hνp hX hY T,norm_mul,norm_div,
    norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hνp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ Real.exp (ν*T)*(Q*(E*Real.exp (-ν*X))*(E*Real.exp (-ν*Y))/(2*ν)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul (hq ν hν) hUx (norm_nonneg _) hQ.le)
        hUy (norm_nonneg _) (by dsimp [E]; positivity)
    _ = C*(Real.exp (ν*T)*Real.exp (-ν*X)*Real.exp (-ν*Y))/ν := by
      dsimp [C]
      field_simp
      ring
    _ = C*Real.exp ((T-(X+Y))*ν)/ν := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 3
      ring

/-- Actual high-frequency PIA density is absolutely integrable in the
strict right-side time window. No assertion at equality or at nu=0. -/
theorem pia_high_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y T : ℝ} (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y) :
    IntegrableOn (fun ν => piaCutDensity p ell ν X Y T) (Ioi 1) := by
  obtain ⟨C,hC,hbound⟩ := pia_density_high_bound p ell hell hX hY
  have hi := (integrableOn_exp_mul_Ioi (a:=T-(X+Y)) (sub_neg.mpr hT) 1).const_mul C
  have hmeas := ((pia_density_continuous p ell hell hX hY T).mono
    (show Ioi (1:ℝ) ⊆ Ioi 0 from by
      intro ν hν
      change 0 < ν
      exact lt_trans (show (0:ℝ) < 1 from zero_lt_one) hν)).aestronglyMeasurable
      (μ:=volume) measurableSet_Ioi
  apply hi.mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  have hb := hbound ν hν.le T
  have hn : 0 ≤ C*Real.exp ((T-(X+Y))*ν) := by positivity
  apply hb.trans
  exact (div_le_iff₀ (lt_trans zero_lt_one hν)).mpr (le_mul_of_one_le_right hn hν.le)

end RWZ.RightJost

#print axioms RWZ.RightJost.pia_strength_uniform_bound
#print axioms RWZ.RightJost.pia_high_integrable
