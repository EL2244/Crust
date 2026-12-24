import GraphIsomorphism.Halving.Guesses
import GraphIsomorphism.Halving.Tables

/-!
# The algorithm answers its own queries (Corollary 12.4)

A query on `m` points is given the price `queryPrice C l = 2 ^ O(l ^ 2)`, where `l = ⌈log m⌉`. By Theorem 12.1 it comes
down to polynomially many queries with `l - 1` in place of `l`, and to `m ^ O(log m)` queries with `3 l / 4`. Together
these cost less than the query itself (`large_query`), which is all that the rule for recursion asks for.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity PermGroups

/-- On `m` points, a query counts as small if it has at most `2 ^ smallDigits m ≈ m ^ (3 / 4)` points. -/
def smallDigits (m : ℕ) : ℕ := Nat.clog 2 m - Nat.clog 2 m / 4

/-- From some size on, Theorem 12.1 applies. -/
theorem eventually_sizes (cameron : Cameron) : ∀ᶠ m in Filter.atTop, Sizes m (2 ^ smallDigits m) := by
  have large : ∀ᶠ m : ℕ in Filter.atTop, (1440 * (Nat.log 2 m + 1)) ^ 32 ≤ m := by growth
  filter_upwards [cameron.threshold, large] with m threshold large
  have cube : m ^ 3 ≤ (2 ^ smallDigits m) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two m) 3).trans <| by
      rw [← pow_mul, ← pow_mul, smallDigits]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  exact ⟨threshold _ cube, cube, large⟩

theorem pow_lg_mono {m n : ℕ} (pos : 0 < m) (le : m ≤ n) : m ^ lg m ≤ n ^ lg n :=
  (Nat.pow_le_pow_right pos (lg_mono le)).trans (Nat.pow_le_pow_left le _)

theorem Sizes.four_le_clog {m t : ℕ} (h : Sizes m t) : 4 ≤ Nat.clog 2 m :=
  (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (le_trans (by omega) h.le)

theorem two_pow_le_of_lt_clog {m l : ℕ} (lt : l < Nat.clog 2 m) : 2 ^ l ≤ m :=
  ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 lt).le

theorem half_le_two_pow {m : ℕ} (pos : 1 ≤ Nat.clog 2 m) : (m + 1) / 2 ≤ 2 ^ (Nat.clog 2 m - 1) := by
  have le := Nat.le_pow_clog Nat.one_lt_two m
  rw [← Nat.sub_add_cancel pos, pow_succ] at le
  omega

variable {α α' : Type} {O : α → Oracle} {e : α → Tree} {e' : α' → Tree} {m t : α → ℕ} {c C : ℕ}

/-- **The recurrence (12.1).** If the queries whose size has fewer binary digits are answered at their prices, then a
query on `m ≥ m₀` points can be answered for less than its own price. -/
theorem large_query (schreier : Schreier) (tame : ∀ n, 2 ≤ n → ∀ (G : Type) [Group G], Tame c n n G)
    (hC : Halving.exponent c + 242 = C) {K : α → Type} [∀ a, Coded (K a)] {χ χ' : ∀ a, List (Fin (m a)) → K a}
    (hm : PTime e m) (hχ : PTime (ext e fun a => List (Fin (m a))) fun p => χ p.1 p.2)
    (hχ' : PTime (ext e fun a => List (Fin (m a))) fun p => χ' p.1 p.2) (query : ∀ a, IsQuery (χ a))
    (sizes : ∀ a, Sizes (m a) (2 ^ smallDigits (m a))) (time : PBound e fun a => m a ^ lg (m a))
    (smaller : ∀ l : α → ℕ, (∀ a, l a < Nat.clog 2 (m a)) →
      Answers O e (fun a => 2 ^ l a) fun a => queryPrice C (l a)) :
    Computes O e (fun a => queryPrice C (Nat.clog 2 (m a)) - 1) fun a => configIsos 7 (χ a) (χ' a) := by
  have four (a) := (sizes a).four_le_clog
  have half (a) : Nat.clog 2 (m a) - 1 < Nat.clog 2 (m a) := by have := four a; omega
  have small (a) : smallDigits (m a) < Nat.clog 2 (m a) := by have := four a; unfold smallDigits; omega
  have setting : Halving O e (fun a => Fin (m a)) c (fun a => 2 ^ smallDigits (m a))
      (fun a => queryPrice C (Nat.clog 2 (m a) - 1)) fun a => queryPrice C (smallDigits (m a)) :=
    { schreier, tame
      points := .fin hm
      ptime := .powNat (.const 2) (by polytime) (hm.pbound.of_le fun a => two_pow_le_of_lt_clog (small a))
      sizes := by simpa only [Fintype.card_fin] using sizes
      time := by simpa only [Fintype.card_fin] using time
      bigQueries := (smaller _ half).mono
        (fun a => by rw [Fintype.card_fin]; exact half_le_two_pow (Nat.one_le_of_lt (four a))) fun _ => le_rfl
      smallQueries := smaller _ small
      price := (time.pow (32 * (C + 1))).of_le fun a =>
        (queryPrice_mono (small a).le).trans (queryPrice_le (le_trans (by omega) (sizes a).le)) }
  refine (setting.five_guesses hχ hχ' query).mono fun a => ?_
  rw [hC, Fintype.card_fin]
  exact Nat.le_sub_one_of_lt (allowance_lt (Nat.le_pow_clog Nat.one_lt_two _) (four a))

/-- Every query on `m ≤ t` points that is given by tables can be answered at the price `price m`. -/
def AnswersTables (O : α → Oracle) (e : α → Tree) (t : α → ℕ) (price : ℕ → ℕ) : Prop :=
  Computes (fun p => O p.1.1) (sub (ext e fun _ => Query) fun p => p.2.Valid (t p.1)) (fun p => price p.1.2.1)
    fun p => p.1.2.answer

theorem AnswersTables.answers (h : AnswersTables O e t fun m => queryPrice C (Nat.clog 2 m)) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) {l : α' → ℕ} (le : ∀ a, 2 ^ l a ≤ t (φ a)) :
    Answers (fun a => O (φ a)) e' (fun a => 2 ^ l a) fun a => queryPrice C (l a) :=
  .of_tables <| (Computes.pull h
    (fun q : With fun a => Query.Valid (2 ^ l a) => ⟨⟨φ q.1.1, q.1.2⟩, q.2.1, q.2.2.trans (le _)⟩)
    ((hφ.pull _ PTree.self.fst).node PTree.self.snd)).mono fun q => queryPrice_mono (Nat.clog_le_of_le_pow q.2.2)

/-- Given a subroutine that answers every query at its price, every query can be answered for less. The finitely many
queries on fewer than `m₀` points are looked up. -/
theorem exists_cheaper (schreier : Schreier) (cameron : Cameron) :
    ∃ C, ∀ {α : Type} {O : α → Oracle} {e : α → Tree} {t : α → ℕ}, (PBound e fun a => t a ^ lg (t a)) →
      (AnswersTables O e t fun m => queryPrice C (Nat.clog 2 m)) →
        AnswersTables O e t fun m => queryPrice C (Nat.clog 2 m) - 1 := by
  obtain ⟨c, tame⟩ := cameron.tame
  obtain ⟨m₀, sizes⟩ := Filter.eventually_atTop.1 (eventually_sizes cameron)
  refine ⟨Halving.exponent c + 242, fun {α O e t} time subroutine => ?_⟩
  refine Computes.branch (fun p => m₀ ≤ p.1.2.1) (by polytime) ?_
    (PTime.computes (Query.ptime_of_lt m₀ (by polytime) fun p => not_le.1 p.2))
  let Large := {p : With fun a => Query.Valid (t a) // m₀ ≤ p.1.2.1}
  exact large_query (m := fun p : Large => p.1.1.2.1) schreier tame rfl (by polytime) (by polytime) (by polytime)
    (fun p => p.1.2.1) (fun p => sizes _ p.2)
    ((time.pull (fun p : Large => p.1.1.1) PTree.self.fst).of_le fun p => pow_lg_mono (sizes _ p.2).pos p.1.2.2)
    fun l fewer => subroutine.answers (fun p : Large => p.1.1.1) PTree.self.fst
      fun p => (two_pow_le_of_lt_clog (fewer p)).trans p.1.2.2

/-- **Corollary 12.4.** Given time `t ^ O(log t)`, queries on at most `t` points need no oracle. -/
theorem answers (schreier : Schreier) (cameron : Cameron) (ht : PTime e t) (two : ∀ a, 2 ≤ t a)
    (time : PBound e fun a => t a ^ lg (t a)) : Answers O e t fun _ => 0 := by
  obtain ⟨C, cheaper⟩ := exists_cheaper schreier cameron
  have affordable := (time.pow (32 * (C + 1))).of_le fun a => queryPrice_le (two a)
  have tables : AnswersTables (fun _ => .silent) e t fun m => queryPrice C (Nat.clog 2 m) :=
    Computes.recursion (O := fun _ => .silent) (kind := fun a => Query.Valid (t a)) (Query.small ht)
      (Query.psize_answer ht) affordable (fun p => queryPrice_mono (Nat.clog_monotone 2 p.2.2))
      (fun _ => Nat.two_pow_pos _) fun O _ => cheaper (O := O) time
  exact .of_tables (Computes.ptime tables).computes

end GraphIsomorphism
