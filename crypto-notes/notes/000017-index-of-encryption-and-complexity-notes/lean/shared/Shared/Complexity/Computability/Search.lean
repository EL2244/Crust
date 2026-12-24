import Shared.Complexity.Computability.Rules

/-! # Searching through a type, and listing an enumerable set -/

noncomputable section

namespace Complexity

open Function

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-- A program can list all elements of the (nonempty) type `β`. -/
class Listable (β : Type) [Coded β] : Prop where
  out : ∃ u : ℕ → β, TuringComputable u ∧ Surjective u

theorem Listable.of_surjective [h : Listable β] (f : β → γ) (hf : TuringComputable f) (onto : Surjective f) : Listable γ :=
  let ⟨_, hu, all⟩ := h.out
  ⟨_, hf.comp hu, onto.comp all⟩

instance : Listable ℕ := ⟨fun n => n, by computable, surjective_id⟩

theorem listable_pairs : Listable (ℕ × ℕ) := by
  -- walk along the diagonals
  let next (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then (0, p.1 + 1) else (p.1 + 1, p.2 - 1)
  refine ⟨fun n => next^[n] (0, 0), by unfold next; computable, fun p => ?_⟩
  have step {p q} (h : ∃ n, next^[n] (0, 0) = p) (eq : next p = q) : ∃ n, next^[n] (0, 0) = q :=
    let ⟨n, h⟩ := h
    ⟨n + 1, by rw [iterate_succ_apply', h, eq]⟩
  have along (x) : ∀ y, (∃ n, next^[n] (0, 0) = (0, x + y)) → ∃ n, next^[n] (0, 0) = (x, y) := by
    induction x with
    | zero => exact fun y h => by rwa [Nat.zero_add] at h
    | succ x ih => exact fun y h => step (ih (y + 1) (by rwa [Nat.add_right_comm] at h)) rfl
  refine along p.1 p.2 ?_
  induction p.1 + p.2 with
  | zero => exact ⟨0, rfl⟩
  | succ s ih => exact step (along s 0 ih) rfl

instance [h : Listable β] [h' : Listable γ] : Listable (β × γ) := by
  obtain ⟨u, hu, onto⟩ := h
  obtain ⟨v, hv, onto'⟩ := h'
  have := listable_pairs
  exact .of_surjective (fun p : ℕ × ℕ => (u p.1, v p.2)) (by computable) fun p =>
    let ⟨i, hi⟩ := onto p.1
    let ⟨j, hj⟩ := onto' p.2
    ⟨(i, j), Prod.ext hi hj⟩

instance : Listable ℤ :=
  .of_surjective (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) (by computable) fun z => ⟨(z.toNat, (-z).toNat), by dsimp only; omega⟩

instance (priority := low) [Finite β] [h : Nonempty β] : Listable β :=
  let ⟨b⟩ := h
  ⟨fun n => (allOf β)[n]?.getD b, by computable, fun c =>
    let ⟨n, h⟩ := List.getElem?_of_mem (mem_allOf c)
    ⟨n, congrArg (Option.getD · b) h⟩⟩

instance [Listable β] : Listable (List β) := by
  obtain ⟨u, hu, onto⟩ : Listable (β × ℕ) := inferInstance
  refine .of_surjective (fun p : ℕ × ℕ => (List.range p.1).map fun i => (u ((fun n => (u n).2)^[i] p.2)).1)
    (by computable) fun l => ?_
  induction l with
  | nil => exact ⟨(0, 0), rfl⟩
  | cons b l ih =>
    obtain ⟨⟨k, n⟩, rfl⟩ := ih
    obtain ⟨m, h⟩ := onto (b, n)
    exact ⟨(k + 1, m), by simp [List.range_succ_eq_map, h]⟩

/-- Exhaustive search: if every `a` has a witness that passes a decidable test, then a witness can be computed. -/
theorem IsDecidable.exists_computable [hβ : Listable β] {q : α → β → Prop} (h : IsDecidable {p : α × β | q p.1 p.2})
    (ex : ∀ a, ∃ b, q a b) : ∃ f : α → β, TuringComputable f ∧ ∀ a, q a (f a) := by
  classical
  obtain ⟨u, hu, onto⟩ := hβ
  have ex (a) : ∃ n, q a (u n) := onto.exists.1 (ex a)
  exact ⟨fun a => u (Nat.find (ex a)), by computable, fun a => Nat.find_spec (ex a)⟩

/-- A projection of an enumerable set is enumerable. -/
theorem IsEnumerable.exists [Listable β] {q : α → β → Prop} (h : IsEnumerable {p : α × β | q p.1 p.2}) :
    IsEnumerable {a | ∃ b, q a b} := by
  obtain ⟨u, hu, onto⟩ : Listable (β × ℕ) := inferInstance
  obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
  refine isEnumerable_iff.2 ⟨{p | ((p.1, (u p.2).1), (u p.2).2) ∈ D}, by computable,
    fun a => ⟨fun ⟨b, hb⟩ => ?_, fun ⟨n, hn⟩ => ⟨(u n).1, (h (a, _)).2 ⟨_, hn⟩⟩⟩⟩
  obtain ⟨t, ht⟩ := (h (a, b)).1 hb
  obtain ⟨n, hn⟩ := onto (b, t)
  exact ⟨n, by simpa [hn] using ht⟩

theorem isDecidable_of_finite {A : Set α} (h : A.Finite) : IsDecidable A :=
  IsDecidable.congr (A := {a | a ∈ sorted h.toFinset}) (by computable) (by simp)

/-- An infinite enumerable set can be listed without repetition, starting from any of its members. -/
theorem IsEnumerable.exists_listing [Listable α] {A : Set α} (h : IsEnumerable A) (inf : A.Infinite) {a : α} (ha : a ∈ A) :
    ∃ x : ℕ → α, TuringComputable x ∧ Injective x ∧ x 0 = a ∧ Set.range x = A := by
  classical
  obtain ⟨u, hu, first, rfl⟩ : ∃ u : ℕ → α, TuringComputable u ∧ u 0 = a ∧ Set.range u = A := by
    obtain ⟨v, hv, onto⟩ : Listable (α × ℕ) := inferInstance
    obtain ⟨D, hD, h⟩ := isEnumerable_iff.1 h
    refine ⟨fun n => if n ≠ 0 ∧ v (n - 1) ∈ D then (v (n - 1)).1 else a, by computable, by simp, Set.ext fun b => ⟨?_, ?_⟩⟩
    · rintro ⟨n, rfl⟩
      dsimp only
      split_ifs with yes
      exacts [(h _).2 ⟨_, yes.2⟩, ha]
    · intro hb
      obtain ⟨t, ht⟩ := (h b).1 hb
      obtain ⟨n, hn⟩ := onto (b, t)
      exact ⟨n + 1, by simp [hn, ht]⟩
  have ex (l : List α) : ∃ n, u n ∉ l := by
    by_contra no
    exact inf (l.toFinset.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; simpa using not_exists.1 no n))
  -- the next member is the first that has not been seen
  let seen (i : ℕ) : List α := (fun l => u (Nat.find (ex l)) :: l)^[i] []
  let x (i : ℕ) : α := u (Nat.find (ex (seen i)))
  have succ (i) : seen (i + 1) = x i :: seen i := iterate_succ_apply' ..
  have mem (i b) : b ∈ seen i ↔ ∃ j < i, x j = b := by
    induction i with
    | zero => exact ⟨nofun, nofun⟩
    | succ i ih => rw [succ, List.mem_cons, ih, Nat.exists_lt_succ_right, or_comm, eq_comm]
  have new {i j} (h : j < i) : x j ≠ x i := fun e => Nat.find_spec (ex (seen i)) ((mem ..).2 ⟨j, h, e⟩)
  have all (i) : ∀ n < i, u n ∈ seen i := by
    induction i with
    | zero => exact nofun
    | succ i ih =>
      intro n hn
      rw [succ, List.mem_cons, or_iff_not_imp_right]
      exact fun no => congrArg u (le_antisymm
        (not_lt.1 fun lt => Nat.find_spec (ex (seen i)) (ih _ (by omega))) (Nat.find_min' _ no))
  refine ⟨x, by unfold x seen; computable,
    fun i j e => le_antisymm (not_lt.1 fun h => new h e.symm) (not_lt.1 fun h => new h e),
    (congrArg u (Nat.le_zero.1 (Nat.find_min' _ List.not_mem_nil))).trans first, Set.ext fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ((mem ..).1 (all (n + 1) n n.lt_succ_self)).imp fun _ h => h.2

end Complexity
