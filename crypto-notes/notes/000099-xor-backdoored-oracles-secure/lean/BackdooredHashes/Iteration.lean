import BackdooredHashes.Statements
import Shared.Cryptography.Ideal.Basic

/-!
# The XOR of two iterated hash functions is broken

This is the remark of Section 1.2, which follows Joux. The first backdoor returns `m + 1` successive collisions of its
compression function. They describe `2 ^ (m + 1)` messages with the same first hash, and the second backdoor picks two
of these that also have the same second hash.
-/

namespace BackdooredHashes
open Cryptography Function

variable {N m b : ℕ}

theorem card_word (ℓ : ℕ) : Fintype.card (Word ℓ) = 2 ^ ℓ := by simp

/-- One backdoor query of `ℓ` bits answers any question about one table that has at most `2 ^ ℓ` possible answers. -/
theorem exists_backdoor_query {α : Type} [Fintype α] (ℓ : ℕ) (fits : Fintype.card α ≤ 2 ^ ℓ) (i : Fin 2)
    (f : Table N m → α) : ∃ A : QueryAlg (Query N m) (List Bit) α,
      A.AtMost 1 ∧ A.CostsAtMost Query.bits ℓ ∧ ∀ H, A.run (oracles H) = f (H i) := by
  obtain ⟨code⟩ := Embedding.nonempty_of_card_le (fits.trans (card_word ℓ).ge)
  have : Nonempty α := ⟨f 0⟩
  have decodable : Injective fun a => List.ofFn (code a) := List.ofFn_injective.comp code.injective
  exact ⟨.ask (.backdoor i ℓ fun h => code (f h)) fun answer => .ret (invFun (fun a => List.ofFn (code a)) answer),
    by simp, by simp [Query.bits], fun H => leftInverse_invFun decodable _⟩

/-- A function with `m`-bit outputs and more than `2 ^ m` inputs has a collision. -/
theorem exists_collision {α : Type} [Fintype α] (size : Fintype.card α = 2 ^ b) (shrinks : m < b) (f : α → Word m) :
    ∃ pair : α × α, pair.1 ≠ pair.2 ∧ f pair.1 = f pair.2 :=
  Prod.exists.2 <| Fintype.exists_ne_map_eq_of_card_lt f <| by
    rw [card_word, size]
    exact Nat.pow_lt_pow_right (by decide) shrinks

/-- **Joux's multicollision.** There are two choices for each of `k` blocks, such that all `2 ^ k` messages have the
same iterated hash. -/
theorem exists_multicollision (shrinks : m < b) (input : Word m × Word b → Fin N) (k : ℕ) (iv : Word m)
    (h : Table N m) : ∃ blocks : Fin k → Bit → Word b, (∀ i, Injective (blocks i)) ∧
      ∃ value, ∀ choice : Word k, iterated input h iv (List.ofFn fun i => blocks i (choice i)) = value := by
  induction k generalizing iv with
  | zero => exact ⟨Fin.elim0, (·.elim0), iv, fun _ => by simp [iterated]⟩
  | succ k ih =>
    obtain ⟨⟨u, v⟩, differ, collide⟩ := exists_collision (card_word b) shrinks fun block => h (input (iv, block))
    obtain ⟨blocks, distinct, value, same⟩ := ih (h (input (iv, u)))
    let first (c : Bit) := if c = 0 then u else v
    have first_distinct : Injective first := fun
      | 0, 0, _ | 1, 1, _ => rfl
      | 0, 1, e => absurd e differ
      | 1, 0, e => absurd e.symm differ
    have first_collide (c : Bit) : h (input (iv, first c)) = h (input (iv, u)) := by
      unfold first
      split_ifs
      exacts [rfl, collide.symm]
    refine ⟨Fin.cons first blocks, Fin.cases first_distinct distinct, value, fun choice => ?_⟩
    simpa [iterated, first_collide] using same fun i => choice i.succ

/-- A collision survives any blocks that are appended to both messages. -/
theorem iterated_append {input : Word m × Word b → Fin N} {h : Table N m} {iv : Word m} {M M' : List (Word b)}
    (collide : iterated input h iv M = iterated input h iv M') (padding : List (Word b)) :
    iterated input h iv (M ++ padding) = iterated input h iv (M' ++ padding) := by
  simp only [iterated, List.foldl_append] at collide ⊢
  rw [collide]

theorem iteration_is_broken : IterationIsBroken := by
  intro N m b shrinks input iv
  let message (blocks : Fin (m + 1) → Bit → Word b) (choice : Word (m + 1)) (i : Fin (m + 1)) := blocks i (choice i)
  -- The first backdoor finds a multicollision.
  choose multicollision distinct value same using exists_multicollision shrinks input (m + 1) (iv 0)
  obtain ⟨A, onceA, shortA, runA⟩ :=
    exists_backdoor_query (b * 2 * (m + 1)) (by simp [pow_mul]) 0 multicollision
  -- The second backdoor finds a collision among its messages.
  choose pair differ collide using fun blocks (h : Table N m) =>
    exists_collision (card_word _) m.lt_succ_self fun choice =>
      iterated input h (iv 1) (List.ofFn (message blocks choice))
  choose B onceB shortB runB using fun blocks =>
    exists_backdoor_query (m + 1 + (m + 1)) (by simp [pow_add]) 1 (pair blocks)
  refine ⟨A.bind fun blocks => (B blocks).map fun p => (message blocks p.1, message blocks p.2),
    onceA.bind fun _ => (onceB _).map _, (shortA.bind fun _ => (shortB _).map _).mono (le_of_eq (by ring)), fun H => ?_⟩
  simp only [QueryAlg.run_bind, QueryAlg.run_map, runA, runB]
  exact ⟨fun equal => differ _ _ (funext fun i => distinct _ i (congrFun equal i)), fun padding => congrArg₂ (· + ·)
    (iterated_append ((same _ _).trans (same _ _).symm) padding) (iterated_append (collide _ _) padding)⟩

end BackdooredHashes
