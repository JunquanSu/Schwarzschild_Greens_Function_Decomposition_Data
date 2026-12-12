import RWZ.ActualFiniteSpectralContourFinite

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex
open scoped Topology

/-- One actual source-W based possible set for BOTH parities and BOTH
banks. No X,Y appears in its definition. -/
def AllPossible (ell : ℕ) (hell : 2≤ell) (k : ℂ) : Prop :=
  (0≤(1:ℝ)*k.re ∧ PossiblePoint .axial ell hell 1 k) ∨
  (0≤(-1:ℝ)*k.re ∧ PossiblePoint .axial ell hell (-1) k) ∨
  (0≤(1:ℝ)*k.re ∧ PossiblePoint .polar ell hell 1 k) ∨
  (0≤(-1:ℝ)*k.re ∧ PossiblePoint .polar ell hell (-1) k)

theorem possible_mem_all (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hb : 0≤σ*k.re)
    (hp : PossiblePoint p ell hell σ k) : AllPossible ell hell k := by
  cases p with
  | axial =>
    rcases hσ with rfl|rfl
    · exact Or.inl ⟨hb,hp⟩
    · exact Or.inr (Or.inl ⟨hb,hp⟩)
  | polar =>
    rcases hσ with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl ⟨hb,hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hb,hp⟩))

theorem actual_all_compact_finite (ell : ℕ) (hell : 2≤ell)
    {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ k∈K, k≠0) :
    {k∈K | AllPossible ell hell k}.Finite := by
  have hh (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
      {k : ℂ | k∈K ∧ 0≤σ*k.re ∧ PossiblePoint p ell hell σ k}.Finite := by
    let B : Set ℂ := K ∩ {k | 0≤σ*k.re}
    have hB : IsCompact B := hK.inter_right
      (isClosed_le continuous_const (by fun_prop : Continuous (fun k : ℂ => σ*k.re)))
    have hz := actual_compact_possible_finite p ell hell hσ hB
      (fun k hk => ⟨hk.2,hK0 k hk.1⟩)
    convert hz using 1
    ext k
    simp only [B,mem_setOf_eq,mem_inter_iff,and_assoc]
  have hf := (((hh .axial (Or.inl rfl)).union (hh .axial (Or.inr rfl))).union
    (hh .polar (Or.inl rfl))).union (hh .polar (Or.inr rfl))
  apply hf.subset
  intro k hk
  rcases hk.2 with h1|h2|h3|h4
  · exact Or.inl (Or.inl (Or.inl ⟨hk.1,h1⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hk.1,h2⟩))
  · exact Or.inl (Or.inr ⟨hk.1,h3⟩)
  · exact Or.inr ⟨hk.1,h4⟩

def outerBox (R c : ℝ) : Set ℂ := Icc (-R) R ×ℂ Icc (-R) c
def originBox (ε : ℝ) : Set ℂ := {k | |k.re|<ε ∧ |k.im|<ε}

theorem origin_box_open (ε : ℝ) : IsOpen (originBox ε) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

/-- The automatic actual finite exclusion set for the literal bounded
Bromwich rectangle with a positive origin cutout. All unknown finite QNM
and cut poles are retained, including AS, for BOTH parities/banks/ALL X,Y. -/
theorem actual_finite_exclusion_set (ell : ℕ) (hell : 2≤ell)
    {ε : ℝ} (hε : 0<ε) (R c : ℝ) :
    ∃ F : Finset ℂ, ∀ k : ℂ, k∈F ↔
      k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k := by
  classical
  let K := outerBox R c \ originBox ε
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).diff (origin_box_open ε)
  have hz : ∀ k∈K, k≠0 := by
    intro k hk he
    exact hk.2 (by simp [originBox,he,hε])
  have hf := actual_all_compact_finite ell hell hK hz
  refine ⟨hf.toFinset,?_⟩
  intro k
  simp only [Set.Finite.mem_toFinset,mem_setOf_eq,K,mem_diff,and_assoc]

theorem actual_regular_off_finite_set (ell : ℕ) (hell : 2≤ell)
    {ε R c : ℝ} {F : Finset ℂ}
    (hF : ∀ k : ℂ, k∈F ↔ k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {k : ℂ} (hb : 0≤σ*k.re)
    (ho : k∈outerBox R c) (hi : k∉originBox ε) (hk : k∉F) :
    RegularPoint p ell hell σ k := by
  apply regular_of_not_possible p ell hell hσ hb
  intro hp
  exact hk ((hF k).mpr ⟨ho,hi,possible_mem_all p ell hell hσ hb hp⟩)

end RWZ.ActualFiniteSpectralContour
