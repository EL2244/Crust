import SpnFromLpn.Keyed.Tables
import SpnFromLpn.Tree.Shuffles

/-!
# Keyed gates on a deck

A gate that writes to the deck shuffles it, since the deck has a wire to spare. The gates on the four wires generate all
shuffles (Fact 6.6).
-/

noncomputable section
namespace SpnFromLpn.Decks
open Complexity Cryptography Equiv Equiv.Perm
open scoped commutatorElement

/-- Adding `φ` to the wire `t` is an even permutation if `φ` ignores `t` and a spare wire `w`. It is a square: twice over,
negate `w` and then add `φ` if `w` is 1. -/
theorem exists_shuffle_of_spare {t w : Fin 4} (ne : w ≠ t) (φ : Str 4 → F2)
    (ignores : ∀ y z : Str 4, (∀ j, j ≠ t → j ≠ w → y j = z j) → φ y = φ z) :
    ∃ c : Shuffle, ∀ y j, c.val y j = y j + if j = t then φ y else 0 := by
  let half (y : Str 4) : Str 4 := fun j => y j + if j = t then (y w + 1) * φ y else if j = w then 1 else 0
  have same (y) : φ (half y) = φ y := ignores _ _ fun j ht hw => by simp [half, ht, hw]
  have twice (y j) : half (half y) j = y j + if j = t then φ y else 0 := by
    change half y j + (if j = t then (half y w + 1) * φ (half y) else _) = _
    rw [same]
    simp only [half, ite_eq_right ne, ite_true]
    generalize y j = a, y w = b, φ y = c
    split_ifs <;> revert a b c <;> decide
  have four (y) : half (half (half (half y))) = y := funext fun j => by
    rw [twice, twice, same, same, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let π : Perm (Str 4) := ⟨half, fun y => half (half (half y)), four, four⟩
  exact ⟨⟨π * π, mem_alternatingGroup.2 (by rw [map_mul]; exact Int.units_mul_self _)⟩, twice⟩

/-- A gate that writes to the deck shuffles it by a function of the other wires. -/
theorem perm_mem_controlled {A : Type} {g : KeyedGate (A ⊕ Fin 4)} (h : g.target.isRight) (k : F2 × F2) :
    ∃ γ, controlled γ = g.perm k := by
  classical
  by_cases valid : g.Valid
  swap
  · exact ⟨1, by rw [map_one, g.perm_of_not_valid valid]⟩
  obtain ⟨u, v, t | t⟩ := g
  · simp at h
  have spare : ∀ (t : Fin 4) (u v : Option (Fin 4)), ∃ w, w ≠ t ∧ u ≠ some w ∧ v ≠ some w := by decide
  obtain ⟨w, ne, hu, hv⟩ := spare t u.getRight? v.getRight?
  have (a : A → F2) := exists_shuffle_of_spare ne (fun y => (Sum.elim a y u + k.1) * (Sum.elim a y v + k.2)) fun y z e => by
    have read : ∀ u : A ⊕ Fin 4, u ≠ .inr t → u.getRight? ≠ some w → Sum.elim a y u = Sum.elim a z u
      | .inl _, _, _ => rfl
      | .inr j, ht, hw => e j (by simpa using ht) (by simpa using hw)
    simp only [read u valid.2.1 hu, read v valid.2.2 hv]
  choose γ hγ using this
  refine ⟨γ, Equiv.ext fun x => funext fun z => ?_⟩
  have split : (Sum.elim (fun a => x (.inl a)) fun j => x (.inr j)) = x := Sum.elim_comp_inl_inr x
  cases z <;> simp [KeyedGate.perm_apply, hγ, valid, split]

/-- If two permutations both move `a`, and no other point, then their commutator is a 3-cycle through `a` and `σ a`. -/
theorem linked_of_meet {H : Subgroup (Perm (Str 4))} {σ τ : Perm (Str 4)} (hσ : σ ∈ H) (hτ : τ ∈ H) {a : Str 4}
    (meet : ∀ y, σ y ≠ y ∧ τ y ≠ y ↔ y = a) : ThreeCycleLinked H a (σ a) := by
  obtain ⟨σa, τa⟩ := (meet a).2 rfl
  have other : τ.symm a ≠ a := fun e => τa (τ.symm_apply_eq.1 e).symm
  have fixed : σ.symm (τ.symm a) = τ.symm a := σ.symm_apply_eq.2 <| by
    by_contra e
    exact other ((meet _).1 ⟨Ne.symm e, by rw [τ.apply_symm_apply]; exact other.symm⟩)
  have value : ⁅σ, τ⁆ a = σ a := by
    change σ (τ (σ.symm (τ.symm a))) = _
    rw [fixed, τ.apply_symm_apply]
  refine .inr ⟨⁅σ, τ⁆, H.mul_mem (H.mul_mem (H.mul_mem hσ hτ) (H.inv_mem hσ)) (H.inv_mem hτ),
    isThreeCycle_commutatorElement (a := a) (Finset.ext fun y => ?_), value ▸ σa, fun e => ?_⟩
  · simpa using meet y
  · exact σa (Equiv.injective _ (e.trans value.symm))

/-- **Fact 6.6.** If two gates have disjoint controls, then exactly one card is moved by both. So there is a 3-cycle through
each edge of the cube. -/
theorem shuffles_le_of_gates {H : Subgroup (Perm (Str 4))} (gates : ∀ (g : KeyedGate (Fin 4)) k, g.perm k ∈ H) :
    alternatingGroup (Str 4) ≤ H := by
  have moves {g : KeyedGate (Fin 4)} (valid : g.Valid) (x y : Str 4) :
      g.perm (x g.fst + 1, x g.snd + 1) y =
        if y g.fst = x g.fst ∧ y g.snd = x g.snd then y + Pi.single g.target 1 else y := by
    have product : ∀ a b c d : F2, (a + (b + 1)) * (c + (d + 1)) = if a = b ∧ c = d then 1 else 0 := by decide
    funext j
    rw [KeyedGate.perm_apply, product]
    by_cases h : y g.fst = x g.fst ∧ y g.snd = x g.snd <;> simp [h, valid, Pi.single_apply]
  have edge (x : Str 4) (i : Fin 4) : ThreeCycleLinked H x (x + Pi.single i 1) := by
    let g : KeyedGate (Fin 4) := ⟨i + 2, i + 3, i⟩
    let h : KeyedGate (Fin 4) := ⟨i, i + 1, i + 2⟩
    have layout : ∀ i : Fin 4, KeyedGate.Valid ⟨i + 2, i + 3, i⟩ ∧ KeyedGate.Valid ⟨i, i + 1, i + 2⟩ ∧
        ∀ j, j = i + 2 ∨ j = i + 3 ∨ j = i ∨ j = i + 1 := by decide
    obtain ⟨hg, hh, cover⟩ := layout i
    have nonzero : ∀ j : Fin 4, (Pi.single j 1 : Str 4) ≠ 0 := by decide
    have aimed (g : KeyedGate (Fin 4)) := gates g (x g.fst + 1, x g.snd + 1)
    have linked := linked_of_meet (aimed g) (aimed h) (a := x) fun y => by
      rw [moves (g := g) hg, moves (g := h) hh]
      constructor
      · rintro ⟨first, second⟩
        obtain ⟨e₁, e₂⟩ := of_not_not fun e => first (ite_eq_right e)
        obtain ⟨e₃, e₄⟩ := of_not_not fun e => second (ite_eq_right e)
        funext j
        rcases cover j with rfl | rfl | rfl | rfl <;> assumption
      · rintro rfl
        simp [nonzero]
    rwa [moves (g := g) hg, ite_eq_left ⟨rfl, rfl⟩] at linked
  refine alternatingGroup_le_of_threeCycle_connected fun x y => ?_
  have path (v : Str 4) (s : Finset (Fin 4)) :
      Relation.ReflTransGen (ThreeCycleLinked H) x (x + ∑ i ∈ s, Pi.single i (v i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ← add_assoc, add_right_comm]
      obtain e | e := F2.eq_zero_or_one (v i) <;> rw [e]
      · rwa [Pi.single_zero, add_zero]
      · exact ih.tail (edge _ i)
  have := path (y - x) Finset.univ
  rwa [Finset.univ_sum_single, add_sub_cancel] at this

end SpnFromLpn.Decks
