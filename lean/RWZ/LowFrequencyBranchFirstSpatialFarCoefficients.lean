import RWZ.LowFrequencyBranchFirstCommonProfile

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter Polynomial
open scoped Topology

/-- Coefficients of the decaying zero-RW infinity solution after
V(r)=r^(-ell) H(1/r). Their actual solution identification is separate;
these are not assumed physical asymptotic coefficients. -/
noncomputable def coefficient (ell : ℕ) : ℕ → ℝ :=
  Nat.rec 1 (fun n previous => (((n:ℝ)+(ell:ℝ)-1)*((n:ℝ)+(ell:ℝ)+3))/
      (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2))*previous)

noncomputable def growth (ell : ℕ) : ℝ := ((ell:ℝ)+3)^2

theorem coefficient_recurrence (ell n : ℕ) :
    (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2))*coefficient ell (n+1)=
      ((n:ℝ)+(ell:ℝ)-1)*((n:ℝ)+(ell:ℝ)+3)*coefficient ell n := by
  have h1 : (n:ℝ)+1≠0 := by positivity
  have h2 : (n:ℝ)+2*(ell:ℝ)+2≠0 := by positivity
  change (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2))*
    ((((n:ℝ)+(ell:ℝ)-1)*((n:ℝ)+(ell:ℝ)+3))/
      (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2))*coefficient ell n)=_
  field_simp [h1,h2]

theorem coefficient_bound (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) :
    0 ≤ coefficient ell n ∧ coefficient ell n ≤ (growth ell)^n := by
  have he : (2:ℝ) ≤ ell := by exact_mod_cast hell
  have hB : 0 < (ell:ℝ)+3 := by positivity
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := by positivity
    have h1 : 0 < (n:ℝ)+1 := by positivity
    have h2 : 0 < (n:ℝ)+2*(ell:ℝ)+2 := by positivity
    have ha : 0 ≤ (n:ℝ)+(ell:ℝ)-1 := by linarith
    have hb : 0 ≤ (n:ℝ)+(ell:ℝ)+3 := by positivity
    have hq1 : ((n:ℝ)+(ell:ℝ)-1)/((n:ℝ)+1) ≤ (ell:ℝ)+3 := by
      apply (div_le_iff₀ h1).mpr
      nlinarith [mul_nonneg hn (show 0 ≤ (ell:ℝ)+2 by positivity)]
    have hq2 : ((n:ℝ)+(ell:ℝ)+3)/((n:ℝ)+2*(ell:ℝ)+2) ≤ (ell:ℝ)+3 := by
      apply (div_le_iff₀ h2).mpr
      have hx : (n:ℝ)+(ell:ℝ)+3 ≤ ((ell:ℝ)+3)*((n:ℝ)+1) := by
        nlinarith [mul_nonneg hn (show 0 ≤ (ell:ℝ)+2 by positivity)]
      exact hx.trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
    have hratio : (((n:ℝ)+(ell:ℝ)-1)*((n:ℝ)+(ell:ℝ)+3))/
        (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2)) ≤ growth ell := by
      rw [mul_div_mul_comm]
      simpa only [growth,pow_two] using mul_le_mul hq1 hq2 (div_nonneg hb h2.le) hB.le
    have hratio0 : 0 ≤ (((n:ℝ)+(ell:ℝ)-1)*((n:ℝ)+(ell:ℝ)+3))/
        (((n:ℝ)+1)*((n:ℝ)+2*(ell:ℝ)+2)) := by positivity
    rw [coefficient]
    refine ⟨mul_nonneg hratio0 ih.1,?_⟩
    calc
      _ ≤ growth ell*(growth ell)^n := mul_le_mul hratio ih.2 ih.1 (sq_nonneg _)
      _ = (growth ell)^(n+1) := by rw [pow_succ,mul_comm]

/-- Exact transformed static-RW operator. With z=1/r this is the
hypergeometric equation with a=ell-1,b=ell+3,c=2ell+2. No frequency
matching or special-function normalization is a premise. -/
theorem normalized_static_operator (ell : ℕ) (z h0 h1 h2 : ℂ) :
    (1-z)*((ell:ℂ)*((ell:ℂ)+1)*h0+2*((ell:ℂ)+1)*z*h1+z^2*h2)-
      z*((ell:ℂ)*h0+z*h1)-((ell:ℂ)*((ell:ℂ)+1)-3*z)*h0=
      z*(z*(1-z)*h2+(2*(ell:ℂ)+2-(2*(ell:ℂ)+3)*z)*h1-
        ((ell:ℂ)-1)*((ell:ℂ)+3)*h0) := by ring

end RWZ.LowFrequencyBranchFirst.SpatialFar
