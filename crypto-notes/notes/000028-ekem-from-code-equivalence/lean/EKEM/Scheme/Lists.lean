import EKEM.Definitions.Encodings
import EKEM.Background.Parameters
import EKEM.Background.Strings

/-! # The pieces of an encoding: their lengths, and that they can be read back -/

noncomputable section
namespace EKEM
open Finset

variable {N length : ℕ}

theorem eq_of_flatMap_eq {α β : Type} {l : List α} {f g : α → List β} (h : l.flatMap f = l.flatMap g)
    (same : ∀ a, (f a).length = (g a).length) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨head, tail⟩ := List.append_inj h (same a)
    exact List.forall_mem_cons.2 ⟨head, ih tail⟩

theorem length_flatMap_sort {β : Type} (S : Finset (Fin N)) (f : Fin N → List β) :
    (S.sort.flatMap f).length = ∑ i ∈ S, (f i).length := by
  rw [List.length_flatMap, ← List.sum_toFinset _ (S.sort_nodup _)]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem length_flatMap_finRange {β : Type} (f : Fin N → List β) :
    ((List.finRange N).flatMap f).length = ∑ i, (f i).length := by
  rw [List.length_flatMap, ← List.sum_toFinset _ (List.nodup_finRange N)]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The number of entries above the diagonal. -/
theorem sum_card_above (S : Finset (Fin N)) : 2 * ∑ i ∈ S, #{j ∈ S | i < j} + #S = #S * #S := by
  have swap : ∑ i ∈ S, #{j ∈ S | i < j} = ∑ i ∈ S, #{j ∈ S | j < i} := by simp only [card_filter]; exact sum_comm
  have row (i) (hi : i ∈ S) : #{j ∈ S | j < i} + #{j ∈ S | i < j} + 1 = #S := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ => lt_asymm), ← card_erase_add_one hi]
    congr 2
    ext j
    simp only [mem_union, mem_filter, mem_erase]
    grind
  have := sum_congr rfl row
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at this
  omega

@[simp] theorem length_entries (v : Fin N → F) (S : Finset (Fin N)) : (entries v S).length = #S := by simp [entries]

theorem entries_inj {v v' : Fin N → F} {S : Finset (Fin N)} : entries v S = entries v' S ↔ ∀ i ∈ S, v i = v' i := by
  simp [entries]

theorem length_encodeSet (S : Finset (Fin N)) : (encodeSet length S).length = (length + 7) / 8 * 8 := by
  simp [encodeSet, padTo, Nat.ceilDiv_eq_add_pred_div]

theorem encodeSet_inj {S S' : Finset (Fin N)} (h : encodeSet length S = encodeSet length S')
    (hS : ∀ j ∈ S, j.val < length) (hS' : ∀ j ∈ S', j.val < length) : S = S' := by
  have same (j : Fin N) (hj : j.val < length) : j ∈ S ↔ j ∈ S' := by
    simp only [encodeSet, padTo, Nat.ceilDiv_eq_add_pred_div, length_first, first_eq_first] at h
    simpa [padded_first, hj, Fin.val_inj] using h j (by omega)
  exact ext fun j => ⟨fun hj => (same j (hS j hj)).1 hj, fun hj => (same j (hS' j hj)).2 hj⟩

theorem length_encodeSymbols (s : List F) : (encodeSymbols s).length = (s.length + 2) / 3 * 16 := by
  simp [encodeSymbols, Nat.ceilDiv_eq_add_pred_div, List.map_const']

theorem encodeSymbols_inj {s s' : List F} (h : encodeSymbols s = encodeSymbols s') (same : s.length = s'.length) :
    s = s' := by
  refine List.ext_getElem same fun i hi hi' => ?_
  rw [encodeSymbols, encodeSymbols, same, Nat.ceilDiv_eq_add_pred_div] at h
  have triple (a b : ℕ → F) (eq : binary 16 (∑ j ∈ range 3, 37 ^ j * (a j).val) =
      binary 16 (∑ j ∈ range 3, 37 ^ j * (b j).val)) (j) (hj : j < 3) : a j = b j := by
    have := (a 0).val_lt; have := (a 1).val_lt; have := (a 2).val_lt
    have := (b 0).val_lt; have := (b 1).val_lt; have := (b 2).val_lt
    simp only [sum_range_succ, sum_range_zero] at eq
    have := binary_inj (by omega) (by omega) eq
    apply ZMod.val_injective
    interval_cases j <;> omega
  have := triple (fun j => s.getD (3 * (i / 3) + j) 0) (fun j => s'.getD (3 * (i / 3) + j) 0)
    (eq_of_flatMap_eq h (by simp) (i / 3) (List.mem_range.2 (by omega))) (i % 3) (by omega)
  simpa [Nat.div_add_mod, hi, hi'] using this

theorem length_encodeMessage (K : Message) : (encodeMessage K).length = 528 := by
  rw [encodeMessage, length_encodeSymbols, List.length_ofFn, κ_eq]

theorem encodeMessage_injective : Function.Injective encodeMessage := fun _ _ h =>
  List.ofFn_injective (encodeSymbols_inj h (by simp))

end EKEM
