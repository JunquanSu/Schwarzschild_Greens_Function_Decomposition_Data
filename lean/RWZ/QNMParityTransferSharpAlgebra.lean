import RWZ.QNMParityTransferResidue

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric MeasureTheory PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Generic ACTUAL finite-IVP wave-direction defect. The free cross mode
is exponentially suppressed at fixed positive X; the remaining forcing
comes from the actual integrable potential, not a differentiated O term. -/
theorem forward_wave_defect {V : ℝ→ℝ} (hVc : Continuous V) (hVi : Integrable V)
    {a R X A E K : ℝ} {s : ℂ} (hRp : 0<R) (hX : 0<X)
    (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) (hs0 : s≠0) (hsR : 1≤‖s‖)
    (hre : s.re≤0) (hnR : R/2≤‖s‖) {u v : ℝ→ℂ}
    (hu : ∀t,HasDerivAt u (v t) t)
    (hv : ∀t,HasDerivAt v ((s^2+(V t:ℂ))*u t) t) (hAX : A≤X)
    (hcoeff : ‖horizonPeriodLeadingInverse s (A:ℂ) (u A,v A/s)‖≤E)
    (hseed : ‖Complex.exp (s*(A:ℂ)) • (u A,v A/s)‖≤K) :
    ‖Complex.exp (s*(X:ℂ))*u X+Complex.exp (s*(X:ℂ))*(v X/s)‖≤
      (4*(sqrt 2*Real.exp (potentialMass V/2)*K)*potentialMass V+2*E/X)/R := by
  let c := horizonPeriodLeadingInverse s (A:ℂ) (u A,v A/s)
  let M := sqrt 2*Real.exp (potentialMass V/2)*K
  let w : RadialState := Complex.exp (s*(X:ℂ)) • (u X,v X/s)
  let f : RadialState := Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)
  have hK : 0≤K := (norm_nonneg _).trans hseed
  have hE : 0≤E := (norm_nonneg _).trans hcoeff
  have hQ : 0≤potentialMass V := integral_nonneg (fun t=>abs_nonneg _)
  have he := QNMActualHorizon.weighted_forward_free_error hVc hVi hs0 hsR hre hu hv A X hAX
  have hM : sqrt 2*Real.exp (potentialMass V/2)*‖Complex.exp (s*(A:ℂ)) • (u A,v A/s)‖≤M :=
    mul_le_mul_of_nonneg_left hseed (by positivity)
  have herr : ‖w-f‖≤2*M*potentialMass V/R := by
    apply he.trans
    calc
      _ ≤ M*potentialMass V/‖s‖ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM hQ) (norm_nonneg _)
      _ ≤ M*potentialMass V/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hnR
      _ = _ := by ring
  have hc : ‖c.1*Complex.exp (2*s*(X:ℂ))‖≤E/(R*X) := by
    rw [norm_mul]
    exact (mul_le_mul ((norm_fst_le c).trans hcoeff)
      (QNMActualRadial.disk_incoming_decay hRp hX haR hs) (norm_nonneg _) hE).trans_eq (by ring)
  have hf : f.1+f.2=2*(c.1*Complex.exp (2*s*(X:ℂ))) := by
    change (Complex.exp (s*(X:ℂ)) • horizonPeriodLeadingFrame s (X:ℂ) c).1+
      (Complex.exp (s*(X:ℂ)) • horizonPeriodLeadingFrame s (X:ℂ) c).2=_
    rw [QNMActualHorizon.positive_weighted_frame]
    ring
  have hid : w.1+w.2=(w-f).1+(w-f).2+(f.1+f.2) := by
    simp only [Prod.fst_sub,Prod.snd_sub]
    ring
  change ‖w.1+w.2‖≤_
  rw [hid,hf]
  calc
    _ ≤ ‖(w-f).1‖+‖(w-f).2‖+‖2*(c.1*Complex.exp (2*s*(X:ℂ)))‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ 2*(2*M*potentialMass V/R)+2*(E/(R*X)) := by
      rw [norm_mul,Complex.norm_ofNat]
      exact add_le_add ((add_le_add ((norm_fst_le _).trans herr) ((norm_snd_le _).trans herr)).trans_eq (by ring))
        (mul_le_mul_of_nonneg_left hc (by norm_num))
    _ = _ := by dsimp [M]; ring

end RWZ.QNMParityTransfer
