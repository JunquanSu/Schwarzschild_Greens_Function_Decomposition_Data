import RWZ.PIAEndpointConsumerRemainder
import RWZ.Dirichlet

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex MeasureTheory intervalIntegral
open scoped Topology

theorem pia_endpoint_inverse_sqrt_integrable {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun ν : ℝ => 1/(ν*Real.sqrt ν)) (Ioi a) := by
  have hp : IntegrableOn (fun ν : ℝ => ν^(-(3/2:ℝ))) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  apply hp.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  have hνp : 0<ν := ha.trans hν
  rw [Real.rpow_neg hνp.le]
  have he : ν^(3/2:ℝ)=ν*Real.sqrt ν := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hνp,Real.rpow_one,←Real.sqrt_eq_rpow]
  rw [he]
  simp only [one_div]

theorem pia_endpoint_leading_continuous (p : Parity) :
    ContinuousOn (piaEndpointLeading p) (Ioi 0) := by
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro ν hν
  exact Complex.ofReal_ne_zero.mpr hν.ne'

theorem pia_endpoint_remainder_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    ContinuousOn (fun ν => piaEndpointRemainder p ell ν X Y) (Ioi 0) :=
  (pia_density_continuous p ell hell hX hY (X+Y)).sub (pia_endpoint_leading_continuous p)

/-- CONDITIONAL high-strength consumer. The integrable remainder is now
proved from the explicit asymptotic premise; no origin statement follows. -/
theorem pia_endpoint_remainder_integrable_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ν0 Cq : ℝ} (hX : 0<X) (hY : 0<Y) (hCq : 0≤Cq)
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    IntegrableOn (fun ν => piaEndpointRemainder p ell ν X Y) (Ioi (max 1 ν0)) := by
  let a := max 1 ν0
  let C := (Cq*piaEndpointUnitBound p ell^2+4*piaEndpointProductError p ell)/2
  have ha : 0<a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmeas : AEStronglyMeasurable (fun ν => piaEndpointRemainder p ell ν X Y)
      (volume.restrict (Ioi a)) :=
    ((pia_endpoint_remainder_continuous p ell hell hX hY).mono
      (fun ν hν => lt_trans ha hν)).aestronglyMeasurable measurableSet_Ioi
  apply ((pia_endpoint_inverse_sqrt_integrable ha).const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  have hν1 : 1≤ν := (le_max_left _ _).trans hν.le
  have hν0 : ν0≤ν := (le_max_right _ _).trans hν.le
  simpa only [C,mul_one_div] using
    pia_endpoint_remainder_given_strength p ell hell hν1 hX hY hCq (hq ν hν0)

theorem pia_endpoint_leading_improper (p : Parity) {a : ℝ} (ha : 0<a) :
    ∃ l : ℂ, Tendsto (fun B : ℝ => ∫ ν in a..B, piaEndpointLeading p ν) atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := cosine_over_x_converges a (2*Real.pi) ha (by positivity)
  let c : ℂ := 2*Complex.I*(piaEndpointParityPhase p:ℂ)
  refine ⟨c*(l:ℂ),?_⟩
  have hh := ((Complex.continuous_ofReal.tendsto l).comp hl).const_mul c
  apply hh.congr'
  filter_upwards [] with B
  have he : (fun ν : ℝ => piaEndpointLeading p ν)=
      fun ν : ℝ => c*((Real.cos (2*Real.pi*ν)/ν:ℝ):ℂ) := by
    funext ν
    dsimp [piaEndpointLeading,c]
    push_cast
    ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  rfl

/-- CONDITIONAL actual-front improper limit. The strength estimate is
explicitly still an input; this is not a completed physical front theorem
until the actual right-return/Stokes consumer supplies that estimate. -/
theorem pia_endpoint_improper_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ν0 Cq : ℝ} (hX : 0<X) (hY : 0<Y) (hCq : 0≤Cq)
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    ∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in (max 1 ν0)..B, piaCutDensity p ell ν X Y (X+Y)) atTop (𝓝 l) := by
  let a := max 1 ν0
  have ha : 0<a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrem := pia_endpoint_remainder_integrable_given_strength p ell hell hX hY hCq hq
  obtain ⟨l,hl⟩ := pia_endpoint_leading_improper p ha
  have hr := intervalIntegral_tendsto_integral_Ioi a hrem tendsto_id
  refine ⟨l+(∫ ν : ℝ in Ioi a, piaEndpointRemainder p ell ν X Y),?_⟩
  apply (hl.add hr).congr'
  filter_upwards [eventually_ge_atTop a] with B hB
  have hsub : uIcc a B⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le hB]
    intro ν hν
    exact lt_of_lt_of_le ha hν.1
  have hiL : IntervalIntegrable (piaEndpointLeading p) volume a B :=
    ((pia_endpoint_leading_continuous p).mono hsub).intervalIntegrable
  have hiR : IntervalIntegrable (fun ν => piaEndpointRemainder p ell ν X Y) volume a B :=
    ((pia_endpoint_remainder_continuous p ell hell hX hY).mono hsub).intervalIntegrable
  change (∫ ν in a..B, piaEndpointLeading p ν)+
    (∫ ν in a..B, piaEndpointRemainder p ell ν X Y)=
    ∫ ν in a..B, piaCutDensity p ell ν X Y (X+Y)
  rw [←intervalIntegral.integral_add hiL hiR]
  have he : (fun ν => piaEndpointLeading p ν+piaEndpointRemainder p ell ν X Y)=
      fun ν => piaCutDensity p ell ν X Y (X+Y) := by
    funext ν
    unfold piaEndpointRemainder
    abel
  rw [he]

end RWZ.RightJost
