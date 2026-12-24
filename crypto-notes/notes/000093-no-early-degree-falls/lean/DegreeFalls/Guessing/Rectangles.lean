import DegreeFalls.Guessing.Event
import DegreeFalls.SecondExample.Monotone

/-!
# The high monomials, rectangle by rectangle

A monomial with `s` and `t` marked variables has the *type* `(a - s, b - t)`. In the bidegree `(a, b)` this is its
bidegree in the unmarked variables. The monomials whose type lies outside a down-set `E` span a quotient of `Λ`. If
`(a, b)` is good for `E`, then the forms are regular on this quotient: we start from the corner, and add the rows and
then the columns. This is the first half of the proof of Lemma 11.1(b).
-/

namespace DegreeFalls.MinRank
open Finset Λ

variable {α γ ι : Type} [DecidableEq α] [DecidableEq γ] {E H H' : Set (ℕ × ℕ)} {a b : ℕ}

/-- The marked bidegrees whose type is at least `(k, l)` and lies outside `E`. -/
def highMarks (E : Set (ℕ × ℕ)) (a b k l : ℕ) : Set (ℕ × ℕ) := {d | d.1 + k ≤ a ∧ d.2 + l ≤ b ∧ (a - d.1, b - d.2) ∉ E}

/-- The monomials in the free variables whose marked bidegree is in `H`. -/
def withMarks (free unmarked : Finset (α ⊕ γ)) (H : Set (ℕ × ℕ)) : Set (Finset (α ⊕ γ)) :=
  {u | u ⊆ free ∧ marks unmarked u ∈ H}

theorem isLowerSet_highMarks (hE : IsLowerSet E) (a b k l : ℕ) : IsLowerSet (highMarks E a b k l) := by
  rintro d d' ⟨(_ : d'.1 ≤ d.1), (_ : d'.2 ≤ d.2)⟩ ⟨_, _, high⟩
  exact ⟨by omega, by omega, mt (hE (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)) high⟩

theorem isLowerSet_withMarks (hH : IsLowerSet H) (free unmarked : Finset (α ⊕ γ)) :
    IsLowerSet (withMarks free unmarked H) :=
  fun _ _ le hu => ⟨Subset.trans le hu.1, hH (marks_mono le) hu.2⟩

/-- A row or column that leaves the down-set `E` does so at a threshold. -/
private theorem exists_threshold (hE : IsLowerSet E) {line : ℕ → ℕ × ℕ} (mono : Monotone line) {n : ℕ}
    (out : line n ∉ E) : ∃ n₀ ≤ n, ∀ j, line j ∈ E ↔ j < n₀ := by
  obtain all | ⟨n₀, eq⟩ := (hE.preimage mono).eq_univ_or_Iio
  exacts [(out (all.ge trivial)).elim, ⟨n₀, not_lt.1 fun lt => out (eq.ge lt), Set.ext_iff.1 eq⟩]

variable [Fintype ι] {f : ι → Λ 𝔽₂ (α ⊕ γ)} {free unmarked : Finset (α ⊕ γ)}

/-- The forms are regular up to `(a, b)` on the monomials whose marked bidegree is in `H`. -/
abbrev RegularWithMarks (f : ι → Λ 𝔽₂ (α ⊕ γ)) (free unmarked : Finset (α ⊕ γ)) (a b : ℕ) (H : Set (ℕ × ℕ)) : Prop :=
  Regular bidegree (fun _ => (1, 1)) (Set.Iic (a, b)) (outside 𝔽₂ (withMarks free unmarked H)) f univ

/-- Adding the marked bidegrees from `c` to `c + m`. -/
private theorem add_layer (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (hH : IsLowerSet H) {k' a' l' b' : ℕ}
    (reg : RegOn f free unmarked k' a' l' b') (before : RegularWithMarks f free unmarked a b H') (c m : ℕ × ℕ)
    (thin : (c.1 = 0 ∨ m.1 = 0) ∧ (c.2 = 0 ∨ m.2 = 0))
    (covered : a - c.1 ≤ min a' (k' + m.1) ∧ b - c.2 ≤ min b' (l' + m.2))
    (layer : ∀ s t, c.1 ≤ s ∧ c.2 ≤ t → ((s, t) ∈ H ↔ s ≤ c.1 + m.1 ∧ t ≤ c.2 + m.2))
    (rest : ∀ s t, (s, t) ∈ H' ↔ (s, t) ∈ H ∧ ¬ (c.1 ≤ s ∧ c.2 ≤ t)) : RegularWithMarks f free unmarked a b H := by
  refine Regular.of_layer (U := unmarked) (free := free) h (isLowerSet_withMarks hH _ _) ∅ c m thin
    (disjoint_empty_left _) ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun u _ le => and_congr_right fun _ => layer _ _ le)
    (fun u => ?_) (reg.regular _ _ fun d ⟨(_ : d.1 + c.1 ≤ a), (_ : d.2 + c.2 ≤ b)⟩ => by omega) before
  rw [and_iff_right (empty_subset u)]
  exact (and_congr_right fun _ => rest _ _).trans and_assoc.symm

/-- If `(a, b)` is good for `E`, then the forms are regular on the monomials whose type lies outside `E`. -/
theorem IsGood.regular (h : Graded bidegree (fun _ => (1, 1)) ⊥ f) (hE : IsLowerSet E)
    (good : IsGood (RegOn f free unmarked) E a b) : RegularWithMarks f free unmarked a b (highMarks E a b 0 0) := by
  obtain ⟨k, l₁, hk, out, corner, columns, rows⟩ := good
  obtain ⟨l, hl, heightₖ⟩ := exists_threshold hE (line := (k, ·)) (monotone_const.prodMk monotone_id) out
  have with_rows (j) (hj : j ≤ l) : RegularWithMarks f free unmarked a b (highMarks E a b k j) := by
    have empty {j} (hb : ¬ j ≤ b) : RegularWithMarks f free unmarked a b (highMarks E a b k j) :=
      .of_no_multipliers fun _ _ _ _ => monomial_mem_outside fun ⟨_, _, _, _⟩ => by omega
    induction hj using Nat.decreasingInduction with
    | self =>
      refine if hb : l ≤ b then ?_ else empty hb
      have : withMarks free unmarked (highMarks E a b k l) = fewMarks free unmarked (a - k) (b - l) := by
        refine Set.ext fun u => Iff.trans (and_congr_right fun _ => ?_) mem_fewMarks.symm
        obtain ⟨s, t⟩ := marks unmarked u
        have := fun le => (heightₖ l).1 ∘ hE (a := (a - s, b - t)) (Prod.mk_le_mk.2 le)
        simp only [highMarks, Set.mem_ofPred_eq, Prod.mk_le_mk]
        grind
      rw [RegularWithMarks, this]
      exact corner.regular _ _ fun d ⟨(_ : d.1 ≤ a), (_ : d.2 ≤ b)⟩ => by omega
    | of_succ j hj before =>
      refine if hb : j ≤ b then ?_ else empty hb
      obtain ⟨k', out, reg⟩ := rows j (hj.trans_le hl) hb
      obtain ⟨k₀, hk₀, width⟩ := exists_threshold hE (line := (·, j)) (monotone_id.prodMk monotone_const) out
      have right : k < k₀ := (width k).1 ((heightₖ j).2 hj)
      have row (s t : ℕ) (e : t + j = b) : (a - s, b - t) ∈ E ↔ a - s < k₀ := by rw [← width, show b - t = j by omega]
      clear rows columns heightₖ width empty
      by_cases ha : k₀ ≤ a
      · refine add_layer h (isLowerSet_highMarks hE _ _ _ _) reg before (0, b - j) (a - k₀, 0) (by simp) (by grind)
          (fun s t => ?_) fun s t => ?_ <;> simp only [highMarks, Set.mem_ofPred_eq] <;> grind
      · convert before using 1
        ext ⟨s, t⟩
        simp only [highMarks, Set.mem_ofPred_eq]
        grind
  suffices with_columns : ∀ i ≤ k, RegularWithMarks f free unmarked a b (highMarks E a b i 0) from
    with_columns 0 k.zero_le
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact with_rows 0 l.zero_le
  | of_succ i hi before =>
    obtain ⟨l', out, reg⟩ := columns i hi
    obtain ⟨l₀, hl₀, heightᵢ⟩ := exists_threshold hE (line := (i, ·)) (monotone_const.prodMk monotone_id) out
    have column (s t : ℕ) (e : s + i = a) : (a - s, b - t) ∈ E ↔ b - t < l₀ := by
      rw [← heightᵢ, show a - s = i by omega]
    clear rows columns heightₖ heightᵢ with_rows
    by_cases hb : l₀ ≤ b
    · refine add_layer h (isLowerSet_highMarks hE _ _ _ _) reg before (a - i, 0) (0, b - l₀) (by simp) (by grind)
        (fun s t => ?_) fun s t => ?_ <;> simp only [highMarks, Set.mem_ofPred_eq] <;> grind
    · convert before using 1
      ext ⟨s, t⟩
      simp only [highMarks, Set.mem_ofPred_eq]
      grind

end DegreeFalls.MinRank
