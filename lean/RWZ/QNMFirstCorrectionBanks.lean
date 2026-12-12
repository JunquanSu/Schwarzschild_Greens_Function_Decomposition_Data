import RWZ.QNMFirstCorrectionIncidence
import RWZ.PhysicalIncidenceN1Banks

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate

noncomputable def firstMinusIncidenceModel (ell : ℕ) (R : ℝ) (s : ℂ) : ℂ :=
  1+3*(horizonPeriodLeadingMu s)^2-
    4*(1-I)*((alpha ell:ℂ)/(sqrt R:ℂ))*(horizonPeriodLeadingMu s)^2

theorem conjugate_first_model (ell : ℕ) (R : ℝ) (s : ℂ) :
    conj (firstIncidenceModel ell R (conj s))=firstMinusIncidenceModel ell R s := by
  have hm : conj (horizonPeriodLeadingMu (conj s))=(horizonPeriodLeadingMu s)⁻¹ := by
    simpa only [PhysicalIncidenceN1.mu,horizon_period_leading_floquet_dictionary] using
      PhysicalIncidenceN1.multiplier_conjugate s
  simp [firstIncidenceModel,firstMinusIncidenceModel,hm,map_ofNat,sub_eq_add_neg]

/-- Opposite-bank first coefficient obtained from the ACTUAL conjugacy
and its OWN regularizer. The whole-disk extension is not an assignment of
raw resonant values and does not identify the two physical banks. -/
theorem actual_minus_incidence_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1) s-firstMinusIncidenceModel ell R s‖≤C/R := by
  obtain ⟨Rp,C,hRp,hC,hp⟩ := actual_incidence_first ell hell ha
  refine ⟨max Rp (PhysicalIncidenceProjector.threshold .axial ell a),C,
    hRp.trans_le (le_max_left _ _),hC,?_⟩
  intro R hR s hs
  have hrp : Rp≤R := (le_max_left _ _).trans hR
  have hrj : PhysicalIncidenceProjector.threshold .axial ell a≤R := (le_max_right _ _).trans hR
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hc := PhysicalIncidenceN1.conjugate_disk hsb
  have hcn : ‖conj s+(R:ℂ)‖≤a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hc
  have he := hp R hrp (conj s) hcn
  rw [PhysicalIncidenceN1.whole_bank_conjugate ell hell ha hrj hsb,
    ←conjugate_first_model ell R s,←map_sub,Complex.norm_conj]
  simpa [PhysicalIncidenceProjector.bankHatA,PhysicalIncidenceProjector.bankScale] using he

end RWZ.QNMFirstCorrection
