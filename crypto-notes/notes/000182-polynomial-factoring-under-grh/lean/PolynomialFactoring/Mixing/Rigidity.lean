import PolynomialFactoring.Mixing.Multiplicity

/-!
# From points to objects

Proposition 11.4 has been proved for points. It passes to tuples one entry at a time, and from codes to their objects.
So the squaring argument never has to be run on anything but points.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

open scoped Matrix

variable {Ω A B C ι : Type} [Fintype Ω] [Fintype ι] [Coding Ω A] [Coding Ω B] [Coding Ω C] {M : Coloring Ω}

variable (M) in
/-- Vectors in `ℝ^ι` that are attached to the objects of `A` are invariant over `b` if their inner products are. -/
def Rigid (b : B) (A ι : Type) [Coding Ω A] [Fintype ι] : Prop :=
  ∀ φ : A → ι → ℝ, (M.Invariant b fun p : A × A => φ p.1 ⬝ᵥ φ p.2) → M.Invariant b φ

theorem invariant_fix_unit {l : ℕ} {W : Fin l → Ω} [M.Short 0 (Fin l → Ω)] {deep : 0 < M.depth} {β : Type} {f : A → β} :
    (M.fix W deep).Invariant () f ↔ M.Invariant W f :=
  invariant_fix.trans ⟨fun h _ _ same => h (by rearrange same), fun h _ _ same => h (by rearrange same)⟩

variable [Fintype A]

/-- Summing vectors over an invariant family of sets keeps their inner products invariant. -/
theorem Invariant.gram_sum [M.Short 90 A] [M.Short 90 C] {φ : A → ι → ℝ} (s : C → Finset A)
    (gram : M.Invariant () fun p : A × A => φ p.1 ⬝ᵥ φ p.2) (hs : M.Invariant () fun p : C × A => p.2 ∈ s p.1) :
    M.Invariant () fun p : C × C => (∑ a ∈ s p.1, φ a) ⬝ᵥ ∑ a ∈ s p.2, φ a := by
  simp only [sum_dotProduct, dotProduct_sum]
  invariant

/-- Rigidity passes to a quotient of part of a sort: give each object the vector of its block. -/
theorem Rigid.quotient [M.Short 100 A] [M.Short 100 C] (h : M.Rigid () C ι) (R : C → A → Prop)
    (hR : M.Invariant () fun p : C × A => R p.1 p.2) (onto : ∀ a, ∃ c, R c a)
    (unique : ∀ {c a a'}, R c a → R c a' → a = a') : M.Rigid () A ι := by
  intro φ gram a a' same
  have value {c : C} {a : A} (r : R c a) : ∑ x with R c x, φ x = φ a :=
    sum_eq_single_of_mem a (mem_filter.2 ⟨mem_univ a, r⟩) fun x hx ne => absurd (unique (mem_filter.1 hx).2 r) ne
  obtain ⟨c, r⟩ := onto a
  obtain ⟨c', same⟩ := same.extend c
  rw [← value r, ← value ((hR (a := (c, a)) (a' := (c', a')) (by rearrange same)).mp r)]
  exact h (fun c => ∑ x with R c x, φ x) (gram.gram_sum (fun c => {x | R c x}) (by invariant)) (by rearrange same)

/-- Rigidity passes to pairs. Over the second entry, the vector does not depend on the first. Its sum over the first
entry is a vector attached to the second, and does not depend on that either. -/
theorem Rigid.pair [Fintype C] [M.Short 100 A] [M.Short 100 C] (h : M.Rigid () C ι) (fibers : ∀ c : C, M.Rigid c A ι) :
    M.Rigid () (A × C) ι := by
  rintro φ gram ⟨a, c⟩ ⟨a', c'⟩ same
  obtain ⟨s, mem⟩ : ∃ s : C → Finset (A × C), ∀ y p, p ∈ s y ↔ M.Same (a, c) p ∧ p.2 = y :=
    ⟨fun y => {p | M.Same (a, c) p ∧ p.2 = y}, by simp⟩
  have hs : M.Invariant () fun p : C × A × C => p.2 ∈ s p.1 := by
    simp only [mem]
    invariant [invariant_same_as (M := M) (a, c)]
  -- On the type of the pair, the vector depends only on the second entry.
  have value {x : A} {y : C} (alike : M.Same (a, c) (x, y)) : ∑ p ∈ s y, φ p = (#(s y) : ℝ) • φ (x, y) := by
    rw [Nat.cast_smul_eq_nsmul, ← sum_const]
    refine sum_congr rfl ?_
    rintro ⟨x', y'⟩ hp
    obtain ⟨alike', rfl⟩ := (mem _ _).1 hp
    exact fibers y' (fun x => φ (x, y')) (by invariant) (by rearrange alike'.symm.trans alike)
  have second : M.Same (c, ()) (c', ()) := by rearrange same
  have sums : ∑ p ∈ s c, φ p = ∑ p ∈ s c', φ p := h (fun y => ∑ p ∈ s y, φ p) (gram.gram_sum s hs) second
  rw [value (.refl _), value (x := a') (by rearrange same),
    ← show #(s c) = #(s c') from Invariant.card s hs second] at sums
  exact funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 (card_pos.2 ⟨(a, c), (mem _ _).2 ⟨.refl _, rfl⟩⟩).ne')
    (congrFun sums i)

theorem rigid_tuples (deep : 2 * rounds Ω ≤ M.depth + 5) (small : Fintype.card ι < grain Ω ^ 20) (l : ℕ)
    (short : M.Short 110 (Fin l → Ω)) : M.Rigid () (Fin l → Ω) ι := by
  induction l with
  | zero => exact fun φ _ _ _ _ => congrArg φ (Subsingleton.elim _ _)
  | succ l ih =>
    have shorter := short.tail
    have pos : 0 < M.depth := by have := ten_le_rounds (Ω := Ω); omega
    have point (W : Fin l → Ω) : M.Rigid W Ω ι := fun φ gram =>
      (invariant_fix_unit (deep := pos)).1
        (invariant_on_points (by have := M.depth_fix W pos; omega) small (invariant_fix_unit.2 gram))
    exact ((ih shorter).pair point).quotient (fun p (u : Fin (l + 1) → Ω) => Fin.cons p.1 p.2 = u)
      invariantMap_cons.graph (fun u => ⟨(u 0, Fin.tail u), Fin.cons_self_tail u⟩) fun h h' => h.symm.trans h'

/-- **Proposition 11.4**, for any sort and over any parameter. Vectors of dimension less than `n ^ (1/3)` are invariant
if their inner products are. -/
theorem rigid [M.Short 120 A] [M.Short 120 B] (deep : 2 * rounds Ω ≤ M.depth) (small : Fintype.card ι < grain Ω ^ 20)
    (b : B) : M.Rigid b A ι := by
  intro φ gram a a' same
  obtain ⟨W, codes⟩ := exists_code (Ω := Ω) b
  have pos : 0 < M.depth := by have := ten_le_rounds (Ω := Ω); omega
  have tuples := rigid_tuples (M := M.fix W pos) (by have := M.depth_fix W pos; omega) small (len Ω A) inferInstance
  -- The vectors are invariant over a code of the parameter, so there are few of them.
  have overCode : M.Invariant W φ := invariant_fix_unit.1 <|
    tuples.quotient (A := A) Codes invariant_codes exists_code Coding.unique φ
      (invariant_fix_unit.2 (gram.mono (M.determines_of_codes codes)))
  refine eq_of_few_blocks (by simp only [eq_iff_dotProduct]; invariant) ?_ same
  linarith only [mul_le_mul_of_nonneg_left (overCode.card_image_le (M.tp a b)) M.slack_pos.le, M.slack_pow_lt_size 2]

end PolynomialFactoring.Coloring
