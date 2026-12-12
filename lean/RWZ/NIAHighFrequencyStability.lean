import RWZ.NIAHighFrequencyDenominator

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

/-- The quantitative inverse-norm-squared estimate used in the actual cut
consumer. All constants come from displayed norm floors and upper bounds. -/
theorem inverse_square_stability {A B : ℂ} (hA : 1/2≤‖A‖) (hB : 1≤‖B‖)
    (hAu : ‖A‖≤3) (hBu : ‖B‖≤2) :
    ‖(A*conj A)⁻¹-(B*conj B)⁻¹‖≤20*‖A-B‖ ∧ ‖(A*conj A)⁻¹‖≤4 := by
  have hAp : 0<‖A‖ := by linarith
  have hBp : 0<‖B‖ := by linarith
  have hAn : A≠0 := norm_pos_iff.mp hAp
  have hBn : B≠0 := norm_pos_iff.mp hBp
  have hai : ‖A‖⁻¹≤2 := by
    norm_num only [one_div,inv_inv,one_mul] at *
    simpa using
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) hA
  have hbi : ‖B‖⁻¹≤1 := by
    simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one hB
  have ha : ‖(A*conj A)⁻¹‖≤4 := by
    rw [norm_inv,norm_mul,norm_conj,mul_inv_rev]
    nlinarith [inv_nonneg.mpr hAp.le]
  have hb : ‖(B*conj B)⁻¹‖≤1 := by
    rw [norm_inv,norm_mul,norm_conj,mul_inv_rev]
    nlinarith [inv_nonneg.mpr hBp.le]
  have hd : ‖B*conj B-A*conj A‖≤5*‖A-B‖ := by
    rw [show B*conj B-A*conj A=(B-A)*conj B+A*conj (B-A) by simp only [map_sub];ring]
    calc
      _≤‖(B-A)*conj B‖+‖A*conj (B-A)‖ := norm_add_le _ _
      _=‖A-B‖*‖B‖+‖A‖*‖A-B‖ := by rw [norm_mul,norm_mul,norm_conj,norm_conj,norm_sub_rev]
      _≤5*‖A-B‖ := by nlinarith [norm_nonneg (A-B)]
  have he : (A*conj A)⁻¹-(B*conj B)⁻¹=
      (A*conj A)⁻¹*(B*conj B-A*conj A)*(B*conj B)⁻¹ := by
    field_simp [hAn,hBn]
  refine ⟨?_,ha⟩
  rw [he,norm_mul,norm_mul]
  calc
    _≤4*(5*‖A-B‖)*1 := by gcongr
    _=_ := by ring

theorem weighted_product_stability {q q0 ε Cq Cx Cy : ℝ} {x y x0 y0 : ℂ}
    (hε : 0≤ε) (hε1 : ε≤1) (hCq : 0≤Cq) (hCx : 0≤Cx) (hCy : 0≤Cy)
    (hq : |q-q0|≤Cq*ε) (hx : ‖x-x0‖≤Cx*ε) (hy : ‖y-y0‖≤Cy*ε)
    (hq0 : |q0|≤4) (hx0 : ‖x0‖≤2) (hy0 : ‖y0‖≤2) :
    ‖(q:ℂ)*x*conj y-(q0:ℂ)*x0*conj y0‖≤
      (Cq*(2+Cx)*(2+Cy)+4*(Cx*(2+Cy)+2*Cy))*ε := by
  have hxx : ‖x‖≤2+Cx := by
    have ht := norm_add_le (x-x0) x0
    rw [sub_add_cancel] at ht
    nlinarith
  have hyy : ‖y‖≤2+Cy := by
    have ht := norm_add_le (y-y0) y0
    rw [sub_add_cancel] at ht
    nlinarith
  have hqc : ‖(q:ℂ)-(q0:ℂ)‖≤Cq*ε := by
    simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hq
  have hq0c : ‖(q0:ℂ)‖≤4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hq0
  rw [show (q:ℂ)*x*conj y-(q0:ℂ)*x0*conj y0=
    ((q:ℂ)-(q0:ℂ))*x*conj y+(q0:ℂ)*((x-x0)*conj y+x0*conj (y-y0)) by
      simp only [map_sub];ring]
  calc
    _≤‖((q:ℂ)-(q0:ℂ))*x*conj y‖+‖(q0:ℂ)*((x-x0)*conj y+x0*conj (y-y0))‖ := norm_add_le _ _
    _≤(Cq*ε)*(2+Cx)*(2+Cy)+4*((Cx*ε)*(2+Cy)+2*(Cy*ε)) := by
      simp only [norm_mul,norm_conj]
      apply add_le_add
      · gcongr
      · apply mul_le_mul hq0c _ (norm_nonneg _) (by norm_num)
        exact (norm_add_le _ _).trans (by simp only [norm_mul,norm_conj];gcongr)
    _=_ := by ring

theorem gap_density_inverse_form (q ν : ℝ) (x y A : ℂ) :
    gapDensity q ν x y A=(1/(4*(Real.pi:ℂ)*(ν:ℂ)))*
      ((q:ℂ)*x*conj y)*(A*conj A)⁻¹ := by
  rw [Complex.mul_conj']
  unfold gapDensity
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Generic intermediate layer only. The final physical wrapper must
substitute actual qN, actual weighted hatted rows and actual N1 rates. -/
theorem gap_density_stability {q q0 ν ε Cq Cx Cy Ca : ℝ} {x y x0 y0 A B : ℂ}
    (hν : 0<ν) (hε : 0≤ε) (hε1 : ε≤1)
    (hCq : 0≤Cq) (hCx : 0≤Cx) (hCy : 0≤Cy)
    (hq : |q-q0|≤Cq*ε) (hx : ‖x-x0‖≤Cx*ε) (hy : ‖y-y0‖≤Cy*ε)
    (he : ‖A-B‖≤Ca*ε) (hq0 : |q0|≤4) (hx0 : ‖x0‖≤2) (hy0 : ‖y0‖≤2)
    (hA : 1/2≤‖A‖) (hB : 1≤‖B‖) (hAu : ‖A‖≤3) (hBu : ‖B‖≤2) :
    ‖gapDensity q ν x y A-gapDensity q0 ν x0 y0 B‖≤
      (4*(Cq*(2+Cx)*(2+Cy)+4*(Cx*(2+Cy)+2*Cy))+320*Ca)*ε/(4*Real.pi*ν) := by
  let K := Cq*(2+Cx)*(2+Cy)+4*(Cx*(2+Cy)+2*Cy)
  have hprod := weighted_product_stability hε hε1 hCq hCx hCy hq hx hy hq0 hx0 hy0
  have hbase : ‖(q0:ℂ)*x0*conj y0‖≤16 := by
    simp only [norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs]
    calc
      |q0| * ‖x0‖*‖y0‖≤4*2*2 := by gcongr
      _=16 := by norm_num
  have hi := inverse_square_stability hA hB hAu hBu
  have hdiff : ‖(A*conj A)⁻¹-(B*conj B)⁻¹‖≤20*Ca*ε :=
    hi.1.trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring))
  have hsum : ‖(((q:ℂ)*x*conj y)-((q0:ℂ)*x0*conj y0))*(A*conj A)⁻¹+
      ((q0:ℂ)*x0*conj y0)*((A*conj A)⁻¹-(B*conj B)⁻¹)‖≤(4*K+320*Ca)*ε := by
    calc
      _≤‖(((q:ℂ)*x*conj y)-((q0:ℂ)*x0*conj y0))*(A*conj A)⁻¹‖+
          ‖((q0:ℂ)*x0*conj y0)*((A*conj A)⁻¹-(B*conj B)⁻¹)‖ := norm_add_le _ _
      _≤(K*ε)*4+16*(20*Ca*ε) := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul hprod hi.2 (norm_nonneg _) (by dsimp [K];positivity)
        · rw [norm_mul]
          exact mul_le_mul hbase hdiff (norm_nonneg _) (by norm_num)
      _=_ := by ring
  rw [gap_density_inverse_form,gap_density_inverse_form]
  have hid : (1/(4*(Real.pi:ℂ)*(ν:ℂ)))*((q:ℂ)*x*conj y)*(A*conj A)⁻¹-
      (1/(4*(Real.pi:ℂ)*(ν:ℂ)))*((q0:ℂ)*x0*conj y0)*(B*conj B)⁻¹=
      (1/(4*(Real.pi:ℂ)*(ν:ℂ)))*
      ((((q:ℂ)*x*conj y)-((q0:ℂ)*x0*conj y0))*(A*conj A)⁻¹+
        ((q0:ℂ)*x0*conj y0)*((A*conj A)⁻¹-(B*conj B)⁻¹)) := by ring
  rw [hid,norm_mul]
  have hscale : ‖1/(4*(Real.pi:ℂ)*(ν:ℂ))‖=1/(4*Real.pi*ν) := by
    simp [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,abs_of_pos hν]
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [K];ring)

end RWZ.NIAHighFrequency
