import RWZ.CompactSourceParameterIntegral

/-! Joint parameter/observer primitives on common finite cutoffs. The affine
unit-interval change of variables never differentiates the diagonal kernel. -/
namespace RWZ.CompactSourceParameter
open Set Filter MeasureTheory GreenKernel
open scoped Topology

noncomputable def primitive (V : ℝ → ℂ) (f : ℝ×ℝ → ℂ) (a : ℝ) (P : ℝ×ℝ) : ℂ :=
  ∫ Y in a..P.2, V Y*f (P.1,Y)

noncomputable def stretched (V : ℝ → ℂ) (f : ℝ×ℝ → ℂ) (a : ℝ)
    (Q : (ℝ×ℝ)×ℝ) : ℂ :=
  V (a+(Q.1.2-a)*Q.2)*f (Q.1.1,a+(Q.1.2-a)*Q.2)

theorem primitive_eq_unit (V : ℝ → ℂ) (f : ℝ×ℝ → ℂ) (a : ℝ) (P : ℝ×ℝ) :
    primitive V f a P = ((P.2-a:ℝ):ℂ)*unitMean (stretched V f a) P := by
  rw [unitMean_eq_interval]
  have he := intervalIntegral.smul_integral_comp_add_mul
    (fun Y : ℝ => V Y*f (P.1,Y)) (a := (0:ℝ)) (b := 1) (P.2-a) a
  have ha : a+(P.2-a)=P.2 := by ring
  simpa only [ha,Complex.real_smul,mul_zero,add_zero,mul_one,add_sub_cancel_left,
    primitive,stretched] using he.symm

theorem primitive_continuous {V : ℝ → ℂ} {f : ℝ×ℝ → ℂ}
    (hV : Continuous V) (hf : Continuous f) (a : ℝ) : Continuous (primitive V f a) := by
  have hs : Continuous (stretched V f a) := by unfold stretched;fun_prop
  have he : primitive V f a = fun P => ((P.2-a:ℝ):ℂ)*unitMean (stretched V f a) P :=
    funext (primitive_eq_unit V f a)
  rw [he]
  exact (by fun_prop : Continuous (fun P : ℝ×ℝ => ((P.2-a:ℝ):ℂ))).mul (unitMean_continuous hs)

theorem primitive_C1 {V : ℝ → ℂ} {f : ℝ×ℝ → ℂ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f) (a : ℝ) : ContDiff ℝ 1 (primitive V f a) := by
  have hq : ContDiff ℝ 1 (fun Q : (ℝ×ℝ)×ℝ => a+(Q.1.2-a)*Q.2) :=
    contDiff_const.add (((contDiff_snd.comp contDiff_fst).sub contDiff_const).mul contDiff_snd)
  have hz : ContDiff ℝ 1 (fun Q : (ℝ×ℝ)×ℝ => Q.1.1) := contDiff_fst.comp contDiff_fst
  have hs : ContDiff ℝ 1 (stretched V f a) := (hV.comp hq).mul (hf.comp (hz.prodMk hq))
  have he : primitive V f a = fun P => ((P.2-a:ℝ):ℂ)*unitMean (stretched V f a) P :=
    funext (primitive_eq_unit V f a)
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_snd.sub contDiff_const)).mul (unitMean_C1 hs)

variable {A : ℝ → ℂ}

noncomputable def finiteSplit (H U : ClassicalSolution A) (f : ℝ×ℝ → ℂ)
    (a b : ℝ) (P : ℝ×ℝ) : ℂ :=
  finiteAction H U (fun Y => f (P.1,Y)) a b P.2

theorem finiteSplit_eq_primitives (H U : ClassicalSolution A) (f : ℝ×ℝ → ℂ)
    (a b : ℝ) (P : ℝ×ℝ) :
    finiteSplit H U f a b P =
      (U.value P.2*primitive H.value f a P - H.value P.2*primitive U.value f b P)/denominator H U := by
  unfold finiteSplit finiteAction primitive
  rw [intervalIntegral.integral_symm (a := P.2) (b := b)]
  ring

theorem finiteSplit_continuous (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (a b : ℝ) : Continuous (finiteSplit H U f a b) := by
  rw [funext (finiteSplit_eq_primitives H U f a b)]
  exact (((U.regularity.continuous.comp continuous_snd).mul
    (primitive_continuous H.regularity.continuous hf a)).sub
      ((H.regularity.continuous.comp continuous_snd).mul
        (primitive_continuous U.regularity.continuous hf b))).div_const _

theorem finiteSplit_C1 (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (a b : ℝ) : ContDiff ℝ 1 (finiteSplit H U f a b) := by
  have he := funext (finiteSplit_eq_primitives H U f a b)
  rw [he]
  exact (((U.regularity.of_le (by norm_num)).comp contDiff_snd).mul
    (primitive_C1 (H.regularity.of_le (by norm_num)) hf a) |>.sub
      (((H.regularity.of_le (by norm_num)).comp contDiff_snd).mul
        (primitive_C1 (U.regularity.of_le (by norm_num)) hf b))).div_const _

end RWZ.CompactSourceParameter
#print axioms RWZ.CompactSourceParameter.finiteSplit_C1
