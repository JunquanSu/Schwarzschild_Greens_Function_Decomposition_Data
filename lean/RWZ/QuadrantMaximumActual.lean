import RWZ.QuadrantMaximumRate
import RWZ.RegularizedIncidenceQuadrant

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem fourth_quadrant_axis_forms {k : ℂ} (hre : 0≤k.re) (him : k.im≤0)
    (haxis : k.re=0 ∨ k.im=0) : k=(‖k‖:ℂ) ∨ k= -Complex.I*(‖k‖:ℂ) := by
  rcases haxis with h|h
  · right
    have he : k= -Complex.I*((-k.im:ℝ):ℂ) := by apply Complex.ext <;> simp [h]
    have hn : ‖k‖= -k.im := by
      calc
        ‖k‖=‖-Complex.I*((-k.im:ℝ):ℂ)‖ := congrArg norm he
        _= -k.im := by rw [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr him)]
    rw [hn]
    exact he
  · left
    have he : k=(k.re:ℂ) := by apply Complex.ext <;> simp [h]
    have hn : ‖k‖=k.re := by
      calc
        ‖k‖=‖(k.re:ℂ)‖ := congrArg norm he
        _=k.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hre]
    rw [hn]
    exact he

/-- Uniform actual RW error on the whole closed fourth quadrant. There is
no supplied matching error, global boundedness or analyticity premise. -/
theorem actual_RW_quadrant_rate (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 C : ℝ, 1≤R0 ∧ 0<C ∧ ∀ k : ℂ, 0≤k.re → k.im≤0 → R0≤‖k‖ →
      ‖RegularizedIncidenceQuadrant.error .axial ell hell k‖≤C/(‖k‖^(1/3:ℝ)) := by
  obtain ⟨a,M,CR,CN,ha,_hao,hM,hCR,hCN,hb,hf,haxis⟩ :=
    RegularizedIncidenceQuadrant.actual_RW_backend ell hell
  let C := max CR CN
  have hC : 0<C := hCR.trans_le (le_max_left _ _)
  have hax : ∀ k : ℂ, 0≤k.re → k.im≤0 → a≤‖k‖ →
      (k.re=0 ∨ k.im=0) →
      ‖RegularizedIncidenceQuadrant.error .axial ell hell k‖≤C/Real.sqrt ‖k‖ := by
    intro k hre him hn haxes
    obtain he|he := fourth_quadrant_axis_forms hre him haxes
    · have h := (haxis ‖k‖ hn).1
      have hn1 : 1≤‖k‖ := ha.trans hn
      have hs : Real.sqrt ‖k‖≤‖k‖ := by
        have he := Real.sq_sqrt (norm_nonneg k)
        nlinarith only [he,Real.sqrt_nonneg ‖k‖,hn1]
      calc
        _≤CR/‖k‖ := by simpa only [←he] using h
        _≤C/Real.sqrt ‖k‖ := div_le_div₀ hC.le (le_max_left _ _)
          (Real.sqrt_pos.mpr (by linarith)) hs
    · have h := (haxis ‖k‖ hn).2
      calc
        _≤CN/Real.sqrt ‖k‖ := by simpa only [←he] using h
        _≤C/Real.sqrt ‖k‖ := div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  refine ⟨(a+1)^3,C+Real.sqrt 2*M,by nlinarith [sq_nonneg a],by positivity,?_⟩
  intro k hre him hn
  exact quadrant_axis_decay_rate ha hC.le hM.le hf hb hax hre him hn

end RWZ
