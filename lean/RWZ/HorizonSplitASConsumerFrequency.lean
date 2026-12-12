import RWZ.HorizonSplitASConsumerAS
import RWZ.HorizonSplitASConsumerHigh

namespace RWZ.HorizonSplitASConsumer
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

/-- Genuine k-bank: the exact preimage of the s-bank under s=-ik. -/
def kBankDomain (σ : ℝ) : Set ℂ := {k | -Complex.I*k∈rayDampingDomain σ}

theorem k_bank_domain (σ : ℝ) (k : ℂ) : k∈kBankDomain σ ↔ 0<σ*k.re := by
  simp [kBankDomain,rayDampingDomain,damping,speed,Complex.mul_re,Complex.mul_im,mul_comm]

theorem k_to_s_bank (σ : ℝ) (z : ℂ) :
    Tendsto (fun k : ℂ => -Complex.I*k) (𝓝[kBankDomain σ] (Complex.I*z))
      (𝓝[rayDampingDomain σ] z) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,self_mem_nhdsWithin⟩
  have hc : Continuous (fun k : ℂ => -Complex.I*k) := by fun_prop
  convert (hc.tendsto (Complex.I*z)).mono_left nhdsWithin_le_nhds using 1
  simp only [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem k_bank_real_nontrivial (σ x : ℝ) (hσ : σ=1 ∨ σ= -1) :
    NeBot (𝓝[kBankDomain σ] (Complex.I*(x:ℂ))) := by
  have ht : Tendsto (fun n : ℕ => Complex.I*strictApproach σ (x:ℂ) n) atTop
      (𝓝[kBankDomain σ] (Complex.I*(x:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.mul (strict_approach_tendsto σ (x:ℂ)),?_⟩
    apply Eventually.of_forall
    intro n
    change -Complex.I*(Complex.I*strictApproach σ (x:ℂ) n)∈rayDampingDomain σ
    simpa only [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul] using
      strict_approach_mem hσ (by simp [damping,speed,Complex.mul_re]) n
  exact ht.neBot

theorem bank_residue_s_to_k {f : ℂ→ℂ} {z r : ℂ} (σ : ℝ)
    (hr : Tendsto (fun s : ℂ => (s-z)*f s) (𝓝[rayDampingDomain σ] z) (𝓝 r)) :
    Tendsto (fun k : ℂ => (k-Complex.I*z)*f (-Complex.I*k))
      (𝓝[kBankDomain σ] (Complex.I*z)) (𝓝 (Complex.I*r)) := by
  have hh := hr.comp (k_to_s_bank σ z)
  have hi := hh.const_mul Complex.I
  convert hi using 1
  funext k
  simp only [Function.comp_def]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem actual_AS_left_reflected_k_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-Complex.I*waeAS ell)*
      ReflectedLowerContours.leftKernel p ell hell σ (-Complex.I*k) X Y)
      (𝓝[kBankDomain σ] (Complex.I*waeAS ell))
      (𝓝 (Complex.I*(fullASResidue p ell X Y-directASResidue p ell hell X Y))) := by
  exact bank_residue_s_to_k
    (f:=fun s => ReflectedLowerContours.leftKernel p ell hell σ s X Y)
    (z:=waeAS ell) (r:=fullASResidue p ell X Y-directASResidue p ell hell X Y)
    σ (actual_AS_left_reflected_residue p ell hell hσ X Y)

theorem actual_high_lattice_k_residues (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ N0 : ℕ,0<N0 ∧ removableASIndex ell<N0 ∧
    ∀ N : ℕ,N0≤N → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ X Y : ℝ,
      NeBot (𝓝[kBankDomain σ] (Complex.I*latticeS N)) ∧
      Tendsto (fun k : ℂ => (k-Complex.I*latticeS N)*ContinuedUP.green p ell hell σ (-Complex.I*k) X Y)
        (𝓝[kBankDomain σ] (Complex.I*latticeS N)) (𝓝 0) ∧
      Tendsto (fun k : ℂ => (k-Complex.I*latticeS N)*
        ReflectedLowerContours.leftKernel p ell hell σ (-Complex.I*k) X Y)
        (𝓝[kBankDomain σ] (Complex.I*latticeS N))
        (𝓝 (-Complex.I*horizonDirectResidue (horizonArcExpansion p ell hell) N X Y)) := by
  obtain ⟨N0,hN0,hAS,hb⟩ := actual_high_lattice_residues p ell hell
  refine ⟨N0,hN0,hAS,?_⟩
  intro N hN σ hσ X Y
  have hh := hb N hN σ hσ X Y
  refine ⟨?_,?_,?_⟩
  · simpa [latticeS] using k_bank_real_nontrivial σ (-((N:ℝ)/2)) hσ
  · simpa only [mul_zero] using bank_residue_s_to_k σ hh.2.2.2.2.1
  · simpa only [mul_neg,neg_mul] using bank_residue_s_to_k σ hh.2.2.2.2.2

end RWZ.HorizonSplitASConsumer
