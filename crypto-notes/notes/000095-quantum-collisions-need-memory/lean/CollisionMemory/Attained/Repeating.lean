import CollisionMemory.Attained.Search
import CollisionMemory.Attained.Printing

/-!
# Repeating the search, and printing what it finds

One table serves for many searches, each in its own part of the positions. After a search we measure, print the pair if it is a
collision, and keep the table. Different searches print different pairs, so the expected number of collisions grows by a
constant with each search.
-/

noncomputable section
namespace CollisionMemory.Search
open Matrix Shared.Quantum Finset Function
open scoped Kronecker
variable {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

variable (X Y I) in
theorem exists_dummy : ∃ Q : Query X Y ((X × Y) × (I → Y)), ∀ f, Q.op f = 1 :=
  exists_query (·.1.1) (fun _ => 1) (fun _ => isUnitary_one) (fun _ _ _ ne => one_apply_ne fun eq => ne (by rw [eq]))
    fun _ _ _ => rfl

variable [AddCommGroup Y]

/-- At most `cost` queries lead to the state `ψ f`, after `n` searches. The pairs printed so far are collisions that lie in
`region`. There are at most `n` of them, and on average at least `n / 10000`. -/
def Finds (cost : ℝ) (n : ℕ) (region : X × X → Prop) (ψ : (X → Y) → Ket ((X × Y) × (I → Y))) : Prop :=
  ∃ (q : ℕ) (μ : (X → Y) → Law (Finset (X × X))), q ≤ cost ∧ Prints q μ ψ ∧
    (∀ f, ∀ pairs ∈ (μ f).support, pairs.card ≤ n ∧ ∀ p ∈ pairs, IsCollision f p ∧ region p) ∧
    n / 10000 ≤ (unif (X → Y)).ex fun f => (μ f).ex fun pairs => pairs.card

namespace Finds
variable {cost cost' : ℝ} {n q : ℕ} {region region' : X × X → Prop} {χ ψ : (X → Y) → Ket ((X × Y) × (I → Y))}
variable {x₀ : X} {pos : I → X}

theorem start (x₀ : X) : Finds 0 0 region fun _ : X → Y => resting x₀ (0 : I → Y) := by
  obtain ⟨Q, -⟩ := exists_dummy X Y I
  rw [resting_eq]
  exact ⟨0, _, by simp, .start Q _, by simp, by simp⟩

theorem mono (h : Finds cost n region ψ) (le : cost ≤ cost') (subset : ∀ p, region p → region' p) : Finds cost' n region' ψ :=
  let ⟨q, μ, few, prints, sound, many⟩ := h
  ⟨q, μ, few.trans le, prints, fun f o ho => (sound f o ho).imp_right fun all p hp => (all p hp).imp_right (subset p), many⟩

/-- A dummy query makes room for the first unitary. -/
theorem turns [Nonempty X] (h : Finds cost n region χ) (turns : Turns χ q ψ) : Finds (cost + 1 + q) n region ψ := by
  obtain ⟨t, μ, few, prints, rest⟩ := h
  refine ⟨t + 1 + q, μ, by push_cast; linarith, ?_, rest⟩
  obtain ⟨first, step, unit, unitary, eq⟩ := turns
  rw [funext eq]
  clear eq
  induction q with
  | zero =>
    obtain ⟨Q, dummy⟩ := exists_dummy X Y I
    simpa only [dummy, evolve_zero, one_mulVec] using prints.unitary Q unit
  | succ q ih =>
    obtain ⟨Q, standard⟩ := exists_query (fun z : (X × Y) × (I → Y) => z.1.1)
      (fun f : X → Y => standardOracle f ⊗ₖ (1 : Op (I → Y))) (fun f => (isUnitary_standardOracle f).kronecker isUnitary_one)
      (fun f a b ne => by simp [standardOracle, basisMap, Prod.ext_iff, ne]) fun _ _ _ => rfl
    simpa only [standard, evolve_succ, ← mulVec_mulVec, Nat.add_assoc] using ih.unitary Q (unitary q)

/-- Throw the table away. -/
theorem clear {table : (X → Y) → I → Y} (h : Finds cost n region fun f => resting x₀ (table f)) :
    Finds (cost + 1) n region fun _ : X → Y => resting x₀ (0 : I → Y) := by
  obtain ⟨t, μ, few, prints, rest⟩ := h
  obtain ⟨Q, dummy⟩ := exists_dummy X Y I
  refine ⟨t + 1, μ, by push_cast; linarith, ?_, rest⟩
  simp only [resting_eq] at prints ⊢
  simpa only [unionLaw_empty] using prints.measure (ν := fun _ => .pure ∅) dummy (fun _ => ∅) (fun _ => ((x₀, 0), 0))
    (fun _ _ _ => rfl) fun _ φ => (sum_ket _ fun _ => φ ∅).symm

variable [Nonempty I]

/-- One more search, among the positions in `R`. -/
theorem search (h : Finds cost n region fun f : X → Y => resting x₀ (f ∘ pos)) {R : Finset X} (injective : Injective pos)
    (apart : ∀ i, pos i ∉ R) (small : Fintype.card I ≤ Fintype.card Y) (large : Fintype.card Y ≤ 2 * (R.card * Fintype.card I))
    (fresh : ∀ i, ∀ x ∈ R, ¬region (pos i, x)) :
    Finds (cost + (2 * √(Fintype.card Y / Fintype.card I) + 2)) (n + 1) (fun p => region p ∨ (∃ i, pos i = p.1) ∧ p.2 ∈ R)
      fun f : X → Y => resting x₀ (f ∘ pos) := by
  have : Nonempty X := ⟨x₀⟩
  have := Classical.decPred (Hit (Y := Y) (I := I) R)
  obtain ⟨q, φ, q_le, unit, turns, success⟩ := exists_search x₀ injective apart small large
  obtain ⟨t, μ, few, prints, sound, many⟩ := h.turns turns
  obtain ⟨Q, dummy⟩ := exists_dummy X Y I
  let label (z : (X × Y) × (I → Y)) : Finset (X × X) := if Hit R z then {found pos z} else ∅
  let ν (f : X → Y) := (unit f).law.map fun x => label ((x, f x), f ∘ pos)
  have count {f : X → Y} {old : Finset (X × X)} (mem : old ∈ (μ f).support) (x : X) :
      (old ∪ label ((x, f x), f ∘ pos)).card = old.card + if Hit R ((x, f x), f ∘ pos) then 1 else 0 := by
    by_cases hit : Hit R ((x, f x), f ∘ pos)
    · simp only [label, ite_eq_left hit]
      exact card_union_of_disjoint (disjoint_singleton_right.2 fun again => fresh _ x hit.1 ((sound f old mem).2 _ again).2)
    · simp only [label, ite_eq_right hit, union_empty, add_zero]
  refine ⟨t + 1, fun f => unionLaw (μ f) (ν f), by push_cast; linarith, ?_, fun f pairs possible => ?_, ?_⟩
  · simp only [resting_eq]
    refine prints.measure dummy label (fun z => ((x₀, 0), z.2)) (fun f z ne => ?_) fun f g => ?_
    · exact congrArg _ (by_contra fun other => ne (ite_eq_right fun both => other both.2))
    · exact ((unit f).ex_law _).trans (sum_holding (φ f) f (f ∘ pos) fun z => g (label z)).symm
  · obtain ⟨old, mem, union⟩ := Law.mem_support_bind.1 possible
    obtain ⟨_, new, rfl⟩ := Law.mem_support_map.1 union
    obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 new
    obtain ⟨le, all⟩ := sound f old mem
    refine ⟨by rw [count mem]; split_ifs <;> omega, fun p hp => (mem_union.1 hp).elim (fun hp => (all p hp).imp_right .inl) ?_⟩
    by_cases hit : Hit R ((x, f x), f ∘ pos)
    · simp only [label, ite_eq_left hit, mem_singleton]
      rintro rfl
      exact ⟨hit.isCollision apart, .inr ⟨⟨_, rfl⟩, hit.1⟩⟩
    · simp [label, hit]
  · rw [Nat.cast_succ, add_div]
    refine (add_le_add many success).trans_eq ?_
    rw [← Law.ex_add]
    refine Law.ex_congr _ fun f => ?_
    rw [← Law.ex_const (μ f) (outcomeProb _ _), ← Law.ex_add]
    refine Law.ex_congr_support _ fun old mem => ?_
    simp only [ν, Law.ex_map, count mem, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Law.ex_add, Law.ex_const]
    rw [← (unit f).pr_law, Law.pr_eq]

/-- One more table, with a search in each of the parts `R b`. -/
theorem table {u : ℕ} (h : Finds cost n region fun _ : X → Y => resting x₀ (0 : I → Y)) {R : Fin u → Finset X}
    (injective : Injective pos) (apart : ∀ b i, pos i ∉ R b) (disjoint : ∀ b b', ∀ x ∈ R b, x ∈ R b' → b = b')
    (small : Fintype.card I ≤ Fintype.card Y) (large : ∀ b, Fintype.card Y ≤ 2 * ((R b).card * Fintype.card I))
    (fresh : ∀ i x, ¬region (pos i, x)) :
    Finds (cost + (Fintype.card I + 2 + u * (2 * √(Fintype.card Y / Fintype.card I) + 2))) (n + u)
      (fun p => region p ∨ ∃ i, pos i = p.1) fun _ : X → Y => resting x₀ (0 : I → Y) := by
  have : Nonempty X := ⟨x₀⟩
  have some (B : Finset (Fin u)) :
      Finds (cost + 1 + Fintype.card I + B.card * (2 * √(Fintype.card Y / Fintype.card I) + 2)) (n + B.card)
        (fun p => region p ∨ (∃ i, pos i = p.1) ∧ ∃ b ∈ B, p.2 ∈ R b) fun f : X → Y => resting x₀ (f ∘ pos) := by
    induction B using Finset.induction_on with
    | empty => exact (h.turns (turns_table x₀ pos)).mono (by simp) fun _ => .inl
    | insert b B new ih =>
      rw [card_insert_of_notMem new]
      refine (ih.search injective (apart b) small (large b) ?_).mono (by push_cast; linarith) ?_
      · rintro i x hx (old | ⟨-, b', mem, hx'⟩)
        exacts [fresh i x old, new (disjoint b b' x hx hx' ▸ mem)]
      · rintro p ((old | ⟨here, b', mem, hx⟩) | ⟨here, hx⟩)
        exacts [.inl old, .inr ⟨here, b', mem_insert_of_mem mem, hx⟩, .inr ⟨here, b, mem_insert_self b B, hx⟩]
  have all := (some univ).clear
  rw [card_univ, Fintype.card_fin] at all
  exact all.mono (by linarith) fun _ => Or.imp_right And.left

/-- The whole algorithm has `a` tables, and searches `u` parts of `r` positions against each of them. -/
theorem tables (x₀ : X) {a u r : ℕ} (room : a * Fintype.card I + u * r ≤ Fintype.card X)
    (small : Fintype.card I ≤ Fintype.card Y) (large : Fintype.card Y ≤ 2 * (r * Fintype.card I)) :
    Finds (a * (Fintype.card I + 2 + u * (2 * √(Fintype.card Y / Fintype.card I) + 2))) (a * u) (fun _ => True)
      fun _ : X → Y => resting x₀ (0 : I → Y) := by
  obtain ⟨⟨place, injective⟩⟩ : Nonempty (Fin a × I ⊕ Fin u × Fin r ↪ X) := Embedding.nonempty_of_card_le (by simpa using room)
  have some (A : Finset (Fin a)) :
      Finds (A.card * (Fintype.card I + 2 + u * (2 * √(Fintype.card Y / Fintype.card I) + 2))) (A.card * u)
        (fun p => ∃ t ∈ A, ∃ i, place (.inl (t, i)) = p.1) fun _ : X → Y => resting x₀ (0 : I → Y) := by
    induction A using Finset.induction_on with
    | empty => simpa only [card_empty, Nat.cast_zero, zero_mul] using start x₀
    | insert t A new ih =>
      rw [card_insert_of_notMem new, Nat.succ_mul]
      refine (ih.table (pos := fun i => place (.inl (t, i))) (R := fun b => univ.image fun j => place (.inr (b, j)))
        (fun _ _ => by simp [injective.eq_iff]) (by simp [injective.eq_iff]) (by simp [injective.eq_iff, eq_comm]) small
        (fun b => ?_) (by simp [injective.eq_iff, new])).mono (by push_cast; linarith) ?_
      · rwa [card_image_of_injective _ fun _ _ => by simp [injective.eq_iff], card_univ, Fintype.card_fin]
      · rintro p (⟨t', mem, old⟩ | here)
        exacts [⟨t', mem_insert_of_mem mem, old⟩, ⟨t, mem_insert_self t A, here⟩]
  simpa only [card_univ, Fintype.card_fin] using (some univ).mono le_rfl fun _ _ => trivial

end Finds
end CollisionMemory.Search
