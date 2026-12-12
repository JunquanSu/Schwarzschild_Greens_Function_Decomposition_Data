import RWZ.PhysicalIncidenceN1Banks
import RWZ.CommonCircleGeometry

/-! Actual RW hatted-incidence matching on fixed-width whole disks.
The two banks have different natural factors and different leading terms.
This packet makes no inverse-incidence, root or whole-circle assertion. -/
namespace RWZ.PhysicalIncidenceN1
open Set Filter Metric GreenKernel
open scoped Topology

/-- A common automatically constructed cutoff and error constant for
BOTH ACTUAL analytic bank families, including every lattice point. -/
theorem actual_banks_ready (ell : ℕ) (hell : 2 ≤ ell) {a : ℝ} (ha : 0 < a) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R →
      AnalyticOnNhd ℂ (PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1)
        (closedBall (-(R:ℂ)) a) ∧
      AnalyticOnNhd ℂ (PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1))
        (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
        ‖PhysicalIncidenceProjector.bankHatA .axial ell hell a R 1 s-(1+3*(mu s)⁻¹^2)‖ ≤ C/Real.sqrt R ∧
        ‖PhysicalIncidenceProjector.bankHatA .axial ell hell a R (-1) s-(1+3*(mu s)^2)‖ ≤ C/Real.sqrt R := by
  obtain ⟨Rp,Cp,hRp,hCp,hp⟩ := actual_plus_error ell hell ha
  obtain ⟨Rm,Cm,hRm,hCm,hm⟩ := actual_minus_error ell hell ha
  let R0 := max Rp (max Rm (PhysicalIncidenceProjector.threshold .axial ell a))
  refine ⟨R0,max Cp Cm,lt_of_lt_of_le hRp (le_max_left _ _),
    lt_of_lt_of_le hCp (le_max_left _ _),?_⟩
  intro R hR
  have hrp : Rp ≤ R := (le_max_left _ _).trans hR
  have hrm : Rm ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hrj : PhysicalIncidenceProjector.threshold .axial ell a ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨PhysicalIncidenceProjector.bankHatA_analytic_disk .axial ell hell ha hrj (Or.inl rfl),
    PhysicalIncidenceProjector.bankHatA_analytic_disk .axial ell hell ha hrj (Or.inr rfl),?_⟩
  intro s hs
  constructor
  · have he := (hp R hrp s hs).trans
      (div_le_div_of_nonneg_right (le_max_left Cp Cm) (Real.sqrt_nonneg R))
    simpa [PhysicalIncidenceProjector.bankHatA,PhysicalIncidenceProjector.bankScale] using he
  · exact (hm R hrm s hs).trans
      (div_le_div_of_nonneg_right (le_max_right Cp Cm) (Real.sqrt_nonneg R))

/-- The raw actual coefficient dictionary is valid only on its original
bank overlap and at ordinary points. Analytic extension values at the
lattice are provided by actual_banks_ready, not assigned raw values. -/
theorem actual_banks_overlap (ell : ℕ) (hell : 2 ≤ ell) {a R σ : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold .axial ell a ≤ R)
    (hσ : σ=1 ∨ σ=-1) (hs : ‖s+(R:ℂ)‖ ≤ a) (hn : HorizonNonresonant s)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    PhysicalIncidenceProjector.bankHatA .axial ell hell a R σ s =
      PhysicalIncidenceProjector.bankFactor σ s*PhysicalIncidence.Ainc .axial ell hell σ s :=
  PhysicalIncidenceProjector.bankHatA_ordinary_overlap .axial ell hell ha hR hσ
    (by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs) hn hd

/-- Consume MAIN's fixed-disk geometry for the bounded-imaginary part of
a left semicircle ONLY. The complementary far sector is not asserted. -/
theorem actual_near_cut_circle_error (ell : ℕ) (hell : 2 ≤ ell) {B : ℝ} (hB : 0 < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ,
      s.re ≤ 0 → ‖s‖ = R → |s.im| ≤ B →
      ‖PhysicalIncidenceProjector.bankHatA .axial ell hell (2*B) R 1 s-(1+3*(mu s)⁻¹^2)‖ ≤ C/Real.sqrt R ∧
      ‖PhysicalIncidenceProjector.bankHatA .axial ell hell (2*B) R (-1) s-(1+3*(mu s)^2)‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_banks_ready ell hell (show 0 < 2*B by positivity)
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs hn hi
  apply (hb R hR).2.2 s
  simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using
    left_circle_near_cut_fixed_disk hs hn hi

end RWZ.PhysicalIncidenceN1
