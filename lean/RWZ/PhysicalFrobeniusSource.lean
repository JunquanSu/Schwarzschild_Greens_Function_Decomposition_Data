import RWZ.PhysicalFrobeniusResidue
import RWZ.PhysicalFrobeniusOperator

namespace RWZ
open Complex Finset Filter
open scoped Topology

noncomputable def physicalSourceFrobeniusCoeff (w : ℕ → ℂ) (s : ℂ) (m : ℕ) : ℂ :=
  (-1)^m*physicalFrobeniusCoeff w s m

theorem physical_source_convolution (w b : ℕ → ℂ) (m : ℕ) :
    physicalSourceCoeff w m+
      ∑ l ∈ Ico 1 m, physicalSourceCoeff w (m-l)*((-1)^l*b l) =
    (-1)^m*(w m+∑ l ∈ Ico 1 m, w (m-l)*b l) := by
  unfold physicalSourceCoeff
  rw [mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro l hl
  have hp : (-1:ℂ)^(m-l)*(-1)^l = (-1:ℂ)^m := by
    rw [←pow_add,Nat.sub_add_cancel (mem_Ico.mp hl).2.le]
  calc
    _ = ((-1:ℂ)^(m-l)*(-1)^l)*(w (m-l)*b l) := by ring
    _ = _ := by rw [hp]

/-- Source q=exp X recurrence, with the exact Taylor coefficients of V(X).
For RW use w=physicalRWCoeff L, and for Z use w=physicalZerilliCoeff lam. -/
theorem physical_source_frobenius_recurrence (w : ℕ → ℂ) (s : ℂ) {m : ℕ}
    (hm : 0 < m) (hs : (m:ℂ)+2*s ≠ 0) :
    (m:ℂ)*((m:ℂ)+2*s)*physicalSourceFrobeniusCoeff w s m =
      physicalSourceCoeff w m+∑ l ∈ Ico 1 m,
        physicalSourceCoeff w (m-l)*physicalSourceFrobeniusCoeff w s l := by
  simp only [physicalSourceFrobeniusCoeff]
  rw [physical_source_convolution]
  calc
    _ = (-1:ℂ)^m*((m:ℂ)*((m:ℂ)+2*s)*physicalFrobeniusCoeff w s m) := by ring
    _ = _ := by rw [physical_frobenius_recurrence w s hm hs]

noncomputable def physicalSourceResidue (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  (-1)^N*physicalFrobeniusResidue w N

/-- The finite source prescription with q coefficients is exactly the signed
H8 obstruction with z coefficients. In particular no parity sign is lost. -/
theorem physical_source_residue_formula (w : ℕ → ℂ) (N : ℕ) :
    physicalSourceResidue w N =
      (physicalSourceCoeff w N+∑ l ∈ Ico 1 N,
        physicalSourceCoeff w (N-l)*physicalSourceFrobeniusCoeff w (-(N:ℂ)/2) l)/(2*(N:ℂ)) := by
  simp only [physicalSourceFrobeniusCoeff,physical_source_convolution]
  unfold physicalSourceResidue physicalFrobeniusResidue horizonObstruction
  ring

theorem physical_source_residue_limit (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    Tendsto (fun s : ℂ => (s+(N:ℂ)/2)*physicalSourceFrobeniusCoeff w s N)
      (𝓝[≠] (-(N:ℂ)/2)) (𝓝 (physicalSourceResidue w N)) := by
  have h := (physical_frobenius_residue_limit w N hN).const_mul ((-1:ℂ)^N)
  convert h using 1
  ext s
  unfold physicalSourceFrobeniusCoeff
  ring

/-- The real positive-axis Volterra parameter nu is twice the paper's s.
Thus the pole s=-N/2 is nu=-N, and the reflected positive solution has nu=N. -/
theorem physical_positive_parameter_recurrence (w : ℕ → ℂ) (nu : ℂ) {m : ℕ}
    (hm : 0 < m) (hs : (m:ℂ)+nu ≠ 0) :
    (m:ℂ)*((m:ℂ)+nu)*physicalSourceFrobeniusCoeff w (nu/2) m =
      physicalSourceCoeff w m+∑ l ∈ Ico 1 m,
        physicalSourceCoeff w (m-l)*physicalSourceFrobeniusCoeff w (nu/2) l := by
  have he : 2*(nu/2) = nu := by ring
  have h := physical_source_frobenius_recurrence w (nu/2) hm (by rwa [he])
  simpa only [he] using h

end RWZ
