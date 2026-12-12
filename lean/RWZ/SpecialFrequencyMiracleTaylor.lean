import RWZ.SpecialFrequencyMiracleSeed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace RWZ
open Complex Set Filter Finset FormalMultilinearSeries
open scoped Topology

noncomputable def miracleJet (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0/(n.factorial:ℂ)

theorem miracle_jet_physical (f : ℂ → ℂ) (n : ℕ) :
    miracleJet f n = physicalTaylorCoeff f n := by
  simp only [miracleJet,physicalTaylorCoeff,div_eq_mul_inv,mul_comm]

theorem miracle_has_taylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f (ofScalars ℂ (miracleJet f)) 0 := hf.hasFPowerSeriesAt

theorem miracle_taylor_abs {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hp : HasFPowerSeriesAt f (ofScalars ℂ a) 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), Summable (fun n => ‖a n*z^n‖) := by
  obtain ⟨r,hr⟩ := hp
  filter_upwards [EMetric.ball_mem_nhds 0 hr.r_pos] with z hz
  have hz' : z ∈ EMetric.ball (0:ℂ) (ofScalars ℂ a).radius :=
    EMetric.ball_subset_ball hr.r_le hz
  simpa only [ofScalars_apply_eq,smul_eq_mul] using
    (ofScalars ℂ a).summable_norm_apply hz'

theorem miracle_taylor_product {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hp : HasFPowerSeriesAt f (ofScalars ℂ a) 0)
    (hq : HasFPowerSeriesAt g (ofScalars ℂ b) 0) :
    HasFPowerSeriesAt (fun z => f z*g z)
      (ofScalars ℂ (fun n => ∑ k ∈ range (n+1), a k*b (n-k))) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hp,hasFPowerSeriesAt_iff.mp hq,
    miracle_taylor_abs hp,miracle_taylor_abs hq] with z hf hg hfa hga
  have hf' : HasSum (fun n => a n*z^n) (f z) := by
    simpa only [coeff_ofScalars,smul_eq_mul,zero_add,mul_comm] using hf
  have hg' : HasSum (fun n => b n*z^n) (g z) := by
    simpa only [coeff_ofScalars,smul_eq_mul,zero_add,mul_comm] using hg
  have hprod := hasSum_sum_range_mul_of_summable_norm hfa hga
  rw [hf'.tsum_eq,hg'.tsum_eq] at hprod
  convert hprod using 1
  · ext n
    simp only [coeff_ofScalars,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have he : z^k*z^(n-k) = z^n := by
      rw [←pow_add,Nat.add_sub_of_le hkn]
    rw [←he]
    ring
  · simp

theorem miracle_jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    miracleJet (fun z => f z*g z) n =
      ∑ k ∈ range (n+1), miracleJet f k*miracleJet g (n-k) := by
  have hp := miracle_taylor_product (miracle_has_taylor hf) (miracle_has_taylor hg)
  have he := hp.eq_formalMultilinearSeries (miracle_has_taylor (hf.mul hg))
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simpa only [coeff_ofScalars] using hc.symm

theorem miracle_jet_deriv (f : ℂ → ℂ) (n : ℕ) :
    miracleJet (deriv f) n = ((n+1:ℕ):ℂ)*miracleJet f (n+1) := by
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold miracleJet
  rw [←iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  push_cast at hn
  field_simp [hn,hf]
  <;> ring

theorem miracle_jet_id (n : ℕ) :
    miracleJet (fun z : ℂ => z) n = if n = 1 then 1 else 0 := by
  have hp := (ContinuousLinearMap.id ℂ ℂ).hasFPowerSeriesAt 0
  have hq := miracle_has_taylor (analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) 0)
  have he := hp.eq_formalMultilinearSeries hq
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  dsimp only at hc
  rw [coeff_ofScalars] at hc
  change miracleJet (_root_.id : ℂ → ℂ) n = _
  rw [←hc]
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

theorem miracle_jet_euler {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    miracleJet (miracleTheta f) n = (n:ℂ)*miracleJet f n := by
  classical
  change miracleJet (fun z => z*deriv f z) n = _
  rw [miracle_jet_mul (f := fun z : ℂ => z) (g := deriv f) analyticAt_id hf.deriv n]
  cases n with
  | zero => simp [miracle_jet_id]
  | succ n =>
    rw [sum_eq_single 1]
    · simp [miracle_jet_id,miracle_jet_deriv]
    · intro k hk hk1
      simp only [miracle_jet_id,if_neg hk1,zero_mul]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))

theorem miracle_jet_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    miracleJet (fun z => f z-g z) n = miracleJet f n-miracleJet g n := by
  unfold miracleJet
  change iteratedDeriv n (f-g) 0/(n.factorial:ℂ) = _
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  ring

theorem miracle_jet_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    miracleJet (fun z => c*f z) n = c*miracleJet f n := by
  unfold miracleJet
  rw [iteratedDeriv_const_mul hf.contDiffAt]
  ring

theorem miracle_series_product_coeff (a b : ℕ → ℂ) (n : ℕ) :
    PowerSeries.coeff ℂ n (PowerSeries.mk a*PowerSeries.mk b) =
      ∑ k ∈ range (n+1), a k*b (n-k) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

end RWZ
