import Mathlib

/-! # Disjoint pairs, and the permutation that exchanges them -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
variable {X : Type} [DecidableEq X] {μ : Finset (X × X)} {e e' : X × X} {a : X} {U : Finset X}

/-- The two members of a pair. -/
def members (e : X × X) : Finset X := {e.1, e.2}

theorem mem_members : a ∈ members e ↔ a = e.1 ∨ a = e.2 := by simp [members]

/-- No element occurs twice in the pairs. -/
structure DisjointPairs (μ : Finset (X × X)) : Prop where
  ne : ∀ e ∈ μ, e.1 ≠ e.2
  eq : ∀ e ∈ μ, ∀ e' ∈ μ, ∀ a, a ∈ members e → a ∈ members e' → e = e'

theorem DisjointPairs.mono {ν : Finset (X × X)} (h : DisjointPairs μ) (sub : ν ⊆ μ) : DisjointPairs ν :=
  ⟨fun e he => h.ne e (sub he), fun e he e' he' => h.eq e (sub he) e' (sub he')⟩

theorem DisjointPairs.two_mul_card_le [Fintype X] (h : DisjointPairs μ) : 2 * #μ ≤ Fintype.card X := by
  have disjoint : ∀ e ∈ μ, ∀ e' ∈ μ, e ≠ e' → Disjoint (members e) (members e') :=
    fun e he e' he' ne => disjoint_left.2 fun a ha ha' => ne (h.eq e he e' he' a ha ha')
  calc 2 * #μ = ∑ _e ∈ μ, 2 := by simp [mul_comm]
    _ = ∑ e ∈ μ, #(members e) := sum_congr rfl fun e he => (card_pair (h.ne e he)).symm
    _ = #(μ.biUnion members) := (card_biUnion fun e he e' he' => disjoint e he e' he').symm
    _ ≤ _ := card_le_univ _

theorem swap_of_notMem (h : a ∉ members e) : swap e.1 e.2 a = a := by
  rw [mem_members, not_or] at h
  exact swap_apply_of_ne_of_ne h.1 h.2

/-- A transposition preserves a set that does not separate its pair. -/
theorem swap_mem_iff (h : e.1 ∈ U ↔ e.2 ∈ U) (a : X) : swap e.1 e.2 a ∈ U ↔ a ∈ U := by grind

theorem DisjointPairs.not_separated (h : DisjointPairs μ) (he : e ∈ μ) (he' : e' ∈ μ) :
    e.1 ∈ members e' ↔ e.2 ∈ members e' := by
  have first : e.1 ∈ members e := mem_members.2 (.inl rfl)
  have second : e.2 ∈ members e := mem_members.2 (.inr rfl)
  exact ⟨fun mem => h.eq e he e' he' _ first mem ▸ second, fun mem => h.eq e he e' he' _ second mem ▸ first⟩

theorem DisjointPairs.commute (h : DisjointPairs μ) (he : e ∈ μ) (he' : e' ∈ μ) :
    swap e.1 e.2 * swap e'.1 e'.2 = swap e'.1 e'.2 * swap e.1 e.2 := by
  by_cases same : e = e'
  · rw [same]
  have apart (a : X) (ha : a = e.1 ∨ a = e.2) : ¬(a = e'.1 ∨ a = e'.2) :=
    fun ha' => same (h.eq e he e' he' a (mem_members.2 ha) (mem_members.2 ha'))
  exact (Perm.disjoint_swap_swap (by simp [h.ne e he, h.ne e' he', apart e.1 (.inl rfl), apart e.2 (.inr rfl)])).commute

/-- A product of commuting factors may be taken in any order. -/
theorem prod_toList_insert {α M : Type} [DecidableEq α] [Monoid M] {s : Finset α} {a : α} (f : α → M) (new : a ∉ s)
    (comm : ∀ b ∈ insert a s, ∀ c ∈ insert a s, Commute (f b) (f c)) :
    ((insert a s).toList.map f).prod = f a * (s.toList.map f).prod := by
  rw [((toList_insert new).map f).prod_eq', List.map_cons, List.prod_cons]
  exact List.pairwise_map.2 <| (nodup_toList _).pairwise_of_forall_ne fun b hb c hc _ =>
    comm b (mem_toList.1 hb) c (mem_toList.1 hc)

/-- The permutation that exchanges the members of each pair. -/
def exchange (μ : Finset (X × X)) : Perm X := (μ.toList.map fun e => swap e.1 e.2).prod

@[simp] theorem exchange_empty : exchange (∅ : Finset (X × X)) = 1 := by simp [exchange]

theorem exchange_insert (h : DisjointPairs (insert e μ)) (new : e ∉ μ) :
    exchange (insert e μ) = swap e.1 e.2 * exchange μ :=
  prod_toList_insert _ new fun _ hb _ hc => h.commute hb hc

theorem exchange_of_notMem (h : ∀ e ∈ μ, a ∉ members e) : exchange μ a = a :=
  (MulAction.stabilizer (Perm X) a).list_prod_mem (List.forall_mem_map.2 fun e he => swap_of_notMem (h e (mem_toList.1 he)))

theorem exchange_of_mem (h : DisjointPairs μ) (he : e ∈ μ) (ha : a ∈ members e) : exchange μ a = swap e.1 e.2 a := by
  have rest : exchange (μ.erase e) a = a :=
    exchange_of_notMem fun e' he' ha' => ne_of_mem_erase he' (h.eq e' (mem_of_mem_erase he') e he a ha' ha)
  rw [← insert_erase he] at h ⊢
  rw [exchange_insert h (notMem_erase e μ), Perm.mul_apply, rest]

theorem exchange_fst (h : DisjointPairs μ) (he : e ∈ μ) : exchange μ e.1 = e.2 := by
  rw [exchange_of_mem h he (mem_members.2 (.inl rfl)), swap_apply_left]

theorem exchange_snd (h : DisjointPairs μ) (he : e ∈ μ) : exchange μ e.2 = e.1 := by
  rw [exchange_of_mem h he (mem_members.2 (.inr rfl)), swap_apply_right]

end QuantumEvenMansour.Majority
