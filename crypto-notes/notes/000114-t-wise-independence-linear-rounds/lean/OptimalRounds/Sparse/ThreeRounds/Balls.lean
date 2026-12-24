import OptimalRounds.Sparse.ColumnGraph

/-!
# Balls in the column graph

Two input columns are adjacent if they meet a common output column. A ball of radius `n` has at most `a ^ (2 n)`
columns. Under (Local-sparsity) it has at least `4 ^ n`, as long as it is small beside the whole graph.
-/

noncomputable section
namespace OptimalRounds.Sparse.ColumnGraph
open Finset

variable {Pos : Type} [Fintype Pos] {m a n k Γ : ℕ} (H : ColumnGraph Pos m a) {A B : Finset (Fin m)} {c c' c'' : Fin m}

/-- The words of a set of input columns. -/
def words (A : Finset (Fin m)) : Finset Pos := {i | H.input i ∈ A}

/-- The output columns that meet a set of input columns. -/
def across (A : Finset (Fin m)) : Finset (Fin m) := (H.words A).image H.output

/-- The input columns at distance at most `n` from `c`. -/
def ball : ℕ → Fin m → Finset (Fin m)
  | 0, c => {c}
  | n + 1, c => H.reverse.across (H.across (ball n c))

variable {H}

@[simp] theorem mem_words {i : Pos} : i ∈ H.words A ↔ H.input i ∈ A := by simp [words]

theorem card_words : #(H.words A) = a * #A := H.card_input_mem A

theorem words_mono (sub : A ⊆ B) : H.words A ⊆ H.words B := fun _ hi => mem_words.2 (sub (mem_words.1 hi))

theorem words_union [DecidableEq Pos] : H.words (A ∪ B) = H.words A ∪ H.words B := by ext; simp

theorem words_compl [DecidableEq Pos] : (H.words A)ᶜ = H.words Aᶜ := by ext; simp

@[simp] theorem words_univ : H.words univ = univ := by ext; simp

theorem disjoint_words (apart : Disjoint A B) : Disjoint (H.words A) (H.words B) :=
  disjoint_left.2 fun _ hA hB => disjoint_left.1 apart (mem_words.1 hA) (mem_words.1 hB)

@[simp] theorem mem_across : c ∈ H.across A ↔ ∃ i, H.input i ∈ A ∧ H.output i = c := by simp [across]

@[simp] theorem ball_zero : H.ball 0 c = {c} := rfl

theorem mem_ball_succ :
    c' ∈ H.ball (n + 1) c ↔ ∃ j, (∃ i, H.input i ∈ H.ball n c ∧ H.output i = H.output j) ∧ H.input j = c' := by
  simp [ball]

theorem mem_ball_one {i j : Pos} (h : H.output i = H.output j) : H.input j ∈ H.ball 1 (H.input i) :=
  mem_ball_succ.2 ⟨j, ⟨i, by simp, h⟩, rfl⟩

theorem ball_trans (h : c' ∈ H.ball n c) (h' : c'' ∈ H.ball k c') : c'' ∈ H.ball (n + k) c := by
  induction k generalizing c'' with
  | zero => rwa [mem_singleton.1 h']
  | succ k ih =>
    obtain ⟨j, ⟨i, hi, same⟩, rfl⟩ := mem_ball_succ.1 h'
    exact mem_ball_succ.2 ⟨j, ⟨i, ih hi, same⟩, rfl⟩

theorem ball_symm (h : c' ∈ H.ball n c) : c ∈ H.ball n c' := by
  induction n generalizing c' with
  | zero => simp [mem_singleton.1 h]
  | succ n ih =>
    obtain ⟨j, ⟨i, hi, same⟩, rfl⟩ := mem_ball_succ.1 h
    exact add_comm 1 n ▸ ball_trans (mem_ball_one same.symm) (ih hi)

theorem disjoint_ball (far : c' ∉ H.ball (2 * n) c) : Disjoint (H.ball n c) (H.ball n c') :=
  disjoint_left.2 fun _ h h' => far (two_mul n ▸ ball_trans h (ball_symm h'))

/-! ## Sizes -/

theorem card_across_le : #(H.across A) ≤ a * #A := card_image_le.trans card_words.le

theorem card_ball_le : #(H.ball n c) ≤ (a ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc #(H.ball (n + 1) c) ≤ a * (a * #(H.ball n c)) := card_across_le.trans (Nat.mul_le_mul_left a card_across_le)
      _ ≤ a * (a * (a ^ 2) ^ n) := by gcongr
      _ = _ := by ring

/-- A small set of input columns meets at least twice as many output columns. -/
theorem LocalSparsity.doubles (sparse : H.LocalSparsity Γ) (ha : 4 ≤ a) (small : Γ * (2 * (a * #A)) ≤ m) :
    2 * #A ≤ #(H.across A) := by
  have four : 4 * #A ≤ a * #A := by gcongr
  have upper := card_across_le (H := H) (A := A)
  have few := sparse A (H.across A) (le_trans (Nat.mul_le_mul_left Γ (by omega)) small)
  have all : #(H.words A) ≤ #{i | H.input i ∈ A ∧ H.output i ∈ H.across A} :=
    card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, mem_words.1 hi, mem_image_of_mem _ hi⟩
  rw [card_words] at all
  omega

theorem LocalSparsity.le_card_ball (sparse : H.LocalSparsity Γ) (ha : 4 ≤ a) (small : Γ * (2 * (a ^ 2) ^ n) ≤ m) :
    4 ^ n ≤ #(H.ball n c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fits {v : ℕ} (h : v ≤ a * (a * (a ^ 2) ^ n)) : Γ * (2 * v) ≤ m :=
      le_trans (by gcongr; exact h.trans_eq (by ring)) small
    have grow (v : ℕ) : v ≤ a * v := Nat.le_mul_of_pos_left v (by omega)
    have bound : a * #(H.ball n c) ≤ a * (a ^ 2) ^ n := Nat.mul_le_mul_left a card_ball_le
    have inner := ih (fits ((grow _).trans (grow _)))
    have there := sparse.doubles (A := H.ball n c) ha (fits (bound.trans (grow _)))
    have back := sparse.reverse.doubles (A := H.across (H.ball n c)) ha
      (fits (Nat.mul_le_mul_left a (card_across_le.trans bound)))
    rw [ball]
    omega

/-! ## Nets -/

variable [NeZero a]

variable (H) in
theorem exists_word (c : Fin m) : ∃ i, H.input i = c := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 ((NeZero.pos a).trans_eq (H.card_input c).symm)
  exact ⟨i, (mem_filter.1 hi).2⟩

theorem not_disjoint_words (meet : ¬Disjoint A B) : ¬Disjoint (H.words A) (H.words B) := by
  obtain ⟨c, hA, hB⟩ := not_disjoint_iff.1 meet
  obtain ⟨i, rfl⟩ := H.exists_word c
  exact not_disjoint_iff.2 ⟨i, mem_words.2 hA, mem_words.2 hB⟩

theorem mem_ball_self : c ∈ H.ball n c := by
  obtain ⟨i, rfl⟩ := H.exists_word c
  induction n with
  | zero => simp
  | succ n ih => exact ball_trans ih (mem_ball_one rfl)

theorem ball_mono (le : n ≤ k) : H.ball n c ⊆ H.ball k c := fun _ h => by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ball_trans h mem_ball_self

variable (H) in
/-- Every set of columns has a net: its points are more than `n` apart, and every point of the set is within `n` of
one. -/
theorem exists_net (n : ℕ) (S : Finset (Fin m)) :
    ∃ net ⊆ S, (∀ c ∈ net, ∀ c' ∈ net, c' ∈ H.ball n c → c = c') ∧ ∀ c ∈ S, ∃ c' ∈ net, c' ∈ H.ball n c := by
  let near : SetRel (Fin m) (Fin m) := {p | p.2 ∈ H.ball n p.1}
  have : near.IsRefl := ⟨fun _ => mem_ball_self⟩
  have : near.IsSymm := ⟨fun _ _ => ball_symm⟩
  obtain ⟨net, -, maximal⟩ := Finite.exists_le_maximal (a := ∅)
    (p := fun net : Set (Fin m) => net ⊆ S ∧ near.IsSeparated net) ⟨Set.empty_subset _, .empty⟩
  lift net to Finset (Fin m) using net.toFinite
  exact ⟨net, maximal.1.1, fun _ hc _ hc' close => by_contra (maximal.1.2 hc hc' · close),
    SetRel.IsCover.of_maximal_isSeparated maximal⟩

end OptimalRounds.Sparse.ColumnGraph
