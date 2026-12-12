import RWZ.QNMFirstCorrectionHorizonSource
import RWZ.QNMFirstCorrectionProfile
import RWZ.QNMFirstCorrectionRemainder

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonFirstPotential (ell : ℕ) (R t : ℝ) : ℂ :=
  ((1-(multipoleL ell:ℂ))/(2*(sqrt 2:ℂ)))/(sqrt R:ℂ)/(besselSecondSqrt (rightPoint t))^3
noncomputable def horizonFirstProfile (ell : ℕ) (s : ℂ) (R t : ℝ) : ℂ :=
  ((R:ℂ)^2/s^2)*horizonFirstPotential ell R t

theorem horizon_point_dictionary (R t : ℝ) :
    horizonCriticalPoint-rightPoint t/(R:ℂ)=horizonCriticalCollarPoint R t := rfl

theorem horizon_scaled_dictionary (s : ℂ) (R t : ℝ) :
    s/(R:ℂ)*rightPoint t=horizonCriticalScaled s R t := by
  rw [horizon_critical_collar_affine]
  rfl

theorem horizon_first_potential_phase (ell : ℕ) (R t : ℝ) :
    horizonFirstPotential ell R t= -I*firstPotential ell R t := by
  unfold horizonFirstPotential firstPotential
  ring_nf
  simp [I_sq]
  ring

theorem horizon_first_profile_phase (ell : ℕ) (s : ℂ) (R t : ℝ) :
    horizonFirstProfile ell s R t= -I*firstProfile ell s R t := by
  unfold horizonFirstProfile firstProfile
  rw [horizon_first_potential_phase]
  ring

theorem horizon_first_profile_weighted (ell : ℕ) {R a : ℝ} {s : ℂ}
    (hR : 0<R) (ha : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) (t : ℝ) :
    (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖horizonFirstProfile ell s R t‖≤4*firstAmplitude ell := by
  rw [horizon_first_profile_phase,norm_mul,norm_neg,norm_I,one_mul]
  exact first_profile_weighted ell hR ha hs t

theorem horizon_profile_remainder (ell : ℕ) :
    ∃B ξ : ℝ,0<B ∧ 0<ξ ∧ ∀(R a t : ℝ) (s : ℂ),
      0<R → 2*a≤R → ‖s+(R:ℂ)‖≤a → ‖rightPoint t‖<ξ^2*R/2 →
      (R*sqrt R*sqrt ‖rightPoint t‖)*
        ‖horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t‖≤4*B := by
  obtain ⟨B,ξ,hB,hξ,h⟩ := actual_horizon_first_scaled_source ell
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro R a t s hR ha hs hcut
  have hn := critical_collar_frequency_lower ha hs
  have hsp : 0<‖s‖ := (show 0<R/2 by linarith).trans_le hn
  have hs0 : s≠0 := norm_pos_iff.mp hsp
  have hR0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hd0 := right_point_nonzero t
  have hbase := h R hR (rightPoint t) (by rw [right_point_re];norm_num) hcut
  change (R*sqrt R*sqrt ‖rightPoint t‖)*
    ‖horizonCriticalPotential ell (horizonCriticalPoint-rightPoint t/(R:ℂ))/(R:ℂ)^2-
      3/(4*(rightPoint t)^2)-horizonFirstPotential ell R t‖≤B at hbase
  rw [horizon_point_dictionary] at hbase
  have heq : horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t=
      ((R:ℂ)^2/s^2)*(horizonCriticalPotential ell (horizonCriticalCollarPoint R t)/(R:ℂ)^2-
        3/(4*(rightPoint t)^2)-horizonFirstPotential ell R t) := by
    unfold horizonCriticalCoefficient horizonFirstProfile
    rw [←horizon_scaled_dictionary]
    simp only [div_pow,mul_pow]
    field_simp [hs0,hR0,hd0]
    ring_nf
    field_simp [hs0,hR0,hd0]
    ring
  have hratio : ‖(R:ℂ)^2/s^2‖≤4 := by
    rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (div_le_iff₀ (sq_pos_of_pos hsp)).mpr
    nlinarith only [hn,sq_nonneg (‖s‖-R/2),hR]
  rw [heq,norm_mul]
  calc
    _≤4*((R*sqrt R*sqrt ‖rightPoint t‖)*
      ‖horizonCriticalPotential ell (horizonCriticalCollarPoint R t)/(R:ℂ)^2-
        3/(4*(rightPoint t)^2)-horizonFirstPotential ell R t‖) := by
      have hm := mul_le_mul_of_nonneg_right hratio
        (norm_nonneg (horizonCriticalPotential ell (horizonCriticalCollarPoint R t)/(R:ℂ)^2-
          3/(4*(rightPoint t)^2)-horizonFirstPotential ell R t))
      nlinarith only [mul_le_mul_of_nonneg_left hm
        (show 0≤R*sqrt R*sqrt ‖rightPoint t‖ by positivity)]
    _≤4*B := mul_le_mul_of_nonneg_left hbase (by norm_num)

theorem horizon_weighted_profile (ell : ℕ) :
    ∃ξ C : ℝ,0<ξ ∧ 0<C ∧ ∀(R a t : ℝ) (s : ℂ),
      0<R → 2*a≤R → ‖s+(R:ℂ)‖≤a → ‖rightPoint t‖<ξ^2*R/2 →
      (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖horizonCriticalCoefficient ell s R t‖≤C := by
  obtain ⟨B,ξ,hB,hξ,hb⟩ := horizon_profile_remainder ell
  refine ⟨ξ,4*firstAmplitude ell+2*B*ξ^2+1,hξ,by have hAmp:=first_amplitude_nonneg ell;positivity,?_⟩
  intro R a t s hR ha hs hcut
  have hbase := hb R a t s hR ha hs hcut
  have hfirst := horizon_first_profile_weighted ell hR ha hs t
  have hratio : ‖rightPoint t‖/R≤ξ^2/2 := (div_le_iff₀ hR).mpr (by linarith only [hcut])
  have he : (sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*
      ‖horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t‖≤2*B*ξ^2 := by
    calc
      _=(‖rightPoint t‖/R)*((R*sqrt R*sqrt ‖rightPoint t‖)*
        ‖horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t‖) := by field_simp;ring
      _≤(ξ^2/2)*(4*B) := mul_le_mul hratio hbase (by positivity) (by positivity)
      _=2*B*ξ^2 := by ring
  have htriangle : ‖horizonCriticalCoefficient ell s R t‖≤
      ‖horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t‖+‖horizonFirstProfile ell s R t‖ := by
    calc
      _=‖(horizonCriticalCoefficient ell s R t-horizonFirstProfile ell s R t)+horizonFirstProfile ell s R t‖ := by rw [sub_add_cancel]
      _≤_ := norm_add_le _ _
  have hm := mul_le_mul_of_nonneg_left htriangle
    (show 0≤sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖ by positivity)
  nlinarith only [hm,he,hfirst]


end RWZ.QNMFirstCorrection
