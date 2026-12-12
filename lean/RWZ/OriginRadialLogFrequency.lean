import RWZ.OriginRadialLogCoefficients
import RWZ.SpecialFrequencyRemovableEll
import RWZ.SpecialFrequencyLaurent

namespace RWZ.OriginRadialLog
open Complex

theorem actual_log_coefficient_factored (L : ℝ) (ν : ℂ) :
    miracleJet (regularizer L ν) 4=
      (ν-(darbouxGamma L:ℂ))*(ν+(darbouxGamma L:ℂ))/16 := by
  rw [actual_log_coefficient]
  unfold darbouxGamma
  push_cast
  ring

theorem actual_log_zero_iff {L v : ℝ} (hL : 6≤L) (hv : 0<v) :
    miracleJet (regularizer L (v:ℂ)) 4=0 ↔ v=darbouxGamma L := by
  rw [actual_log_coefficient_factored]
  constructor
  · intro hz
    have hm : ((v:ℂ)-(darbouxGamma L:ℂ))*((v:ℂ)+(darbouxGamma L:ℂ))=0 :=
      (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    rcases mul_eq_zero.mp hm with hm|hp
    · exact Complex.ofReal_injective (sub_eq_zero.mp hm)
    · have hh := congrArg Complex.re hp
      simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh
      linarith [special_gamma_positive hL]
  · intro h
    rw [h,sub_self,zero_mul,zero_div]

theorem actual_lattice_log_zero_iff (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    miracleJet (regularizer (multipoleL ell) ((N:ℂ)/2)) 4=0 ↔ N=removableASIndex ell := by
  have hc : (((N:ℝ)/2:ℝ):ℂ)=(N:ℂ)/2 := by push_cast;rfl
  rw [←hc,actual_log_zero_iff (multipole_L_bound ell hell) (by positivity : 0<(N:ℝ)/2)]
  have hf := removable_as_index_frequency ell
  constructor
  · intro h
    have he : (N:ℝ)=(removableASIndex ell:ℝ) := by linarith
    exact_mod_cast he
  · intro h
    subst N
    linarith

theorem actual_nonAS_lattice_log_nonzero (ell : ℕ) (hell : 2≤ell) {N : ℕ}
    (hN : 0<N) (hAS : N≠removableASIndex ell) :
    miracleJet (regularizer (multipoleL ell) ((N:ℂ)/2)) 4≠0 :=
  (not_congr (actual_lattice_log_zero_iff ell hell hN)).mpr hAS

theorem actual_ell_two_first_log_control : miracleJet (regularizer 6 ((1:ℂ)/2)) 4= -63/64 := by
  rw [actual_log_coefficient]
  norm_num

theorem actual_ell_two_AS_log_control : miracleJet (regularizer 6 (4:ℂ)) 4=0 := by
  rw [actual_log_coefficient]
  norm_num

end RWZ.OriginRadialLog
