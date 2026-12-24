import ConstantNoise.Background.Elimination
import ConstantNoise.Programming.Tables

/-! # Finding a common key in two lists

One list is written into a table, and the keys of the other are looked up. -/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset

/-- If two lists of keys and values have a key in common, then `find` returns the values of two such entries. -/
def FindsCollision {ι κ K V : Type} (find : (ι → K × V) × (κ → K × V) → V × V) : Prop :=
  ∀ (left : ι → K × V) (right : κ → K × V), (∃ i j, (left i).1 = (right j).1) →
    ∃ i j, (left i).1 = (right j).1 ∧ find (left, right) = ((left i).2, (right j).2)

variable (ι κ K V : Type) [Fintype ι] [Fintype κ] [Bits K] [Bits V]

/-- A circuit of linear size picks one of the flagged entries of a list. -/
theorem exists_pick_flagged [Nonempty V] : ∃ pick : (ι → F2 × V) → V, HasCirc pick (Fintype.card ι * (3 * len V)) ∧
    ∀ list, (∃ i, (list i).1 = 1) → ∃ i, (list i).1 = 1 ∧ pick list = (list i).2 := by
  classical
  suffices ∀ S : Finset ι, ∃ pick : (ι → F2 × V) → V, HasCirc pick (#S * (3 * len V)) ∧
      ∀ list, ∀ i ∈ S, (list i).1 = 1 → ∃ i, (list i).1 = 1 ∧ pick list = (list i).2 from
    (this univ).imp fun _ h => ⟨h.1, fun list ⟨i, hi⟩ => h.2 list i (mem_univ i) hi⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary V, (IsProj.const _).hasCirc, by simp⟩
  | insert j S new ih =>
    obtain ⟨pick, circuit, spec⟩ := ih
    refine ⟨_, ((wires fun list : ι → F2 × V => (list j).1).ite (wires fun list : ι → F2 × V => (list j).2) circuit).mono
      (by rw [card_insert_of_notMem new]; exact le_of_eq (by ring)), fun list i mem flagged => ?_⟩
    by_cases here : (list j).1 = 1
    · exact ⟨j, here, ite_eq_left here⟩
    · rw [ite_eq_right here]
      exact spec list i ((mem_insert.1 mem).resolve_left fun e => here (e ▸ flagged)) flagged

/-- A common key is found in time linear in the size of the two lists. -/
theorem exists_collision [Faithful K] [ZeroBits V] : ∃ find : (ι → K × V) × (κ → K × V) → V × V, FindsCollision find ∧
    Computes find ((Fintype.card ι + Fintype.card κ) * (2 * len K + 7 * len V + 3) + 1) := by
  classical
  have : Nonempty V := ⟨ZeroBits.zeroBits⟩
  obtain ⟨pick, circuit, picks⟩ := exists_pick_flagged ι (V × V)
  let X := (ι → K × V) × (κ → K × V)
  let written (right : κ → K × V) (entries : List κ) (start : Table K (F2 × V)) :=
    entries.foldl (fun table j => Function.update table (right j).1 (1, (right j).2)) start
  have contents (right entries start key) : (∃ j, (right j).1 = key ∧ written right entries start key = (1, (right j).2)) ∨
      (∀ j ∈ entries, (right j).1 ≠ key) ∧ written right entries start key = start key := by
    induction entries generalizing start with
    | nil => exact .inr ⟨by simp, rfl⟩
    | cons j entries ih =>
      rcases ih (Function.update start (right j).1 (1, (right j).2)) with found | ⟨absent, same⟩
      · exact .inl found
      by_cases h : (right j).1 = key
      · exact .inl ⟨j, h, same.trans (by simp [h])⟩
      · exact .inr ⟨List.forall_mem_cons.2 ⟨h, absent⟩, same.trans (Function.update_of_ne (Ne.symm h) _ _)⟩
  have writing := Updates.foldl (f := fun j (table : Table K (F2 × V)) (p : X) => Function.update table (p.2 j).1 (1, (p.2 j).2))
    univ.toList fun j _ => Updates.store.comp_proj (g := fun p : X => ((p.2 j).1, (1 : F2), (p.2 j).2)) (by is_proj)
  have reading := Updates.reads (f := fun (table : Table K (F2 × V)) (p : X × Unit) i => table (p.1.1 i).1) fun i =>
    Updates.lookup.comp_proj (g := fun p : X × Unit => (p.1.1 i).1) (by is_proj)
  have picking := circuit.comp_proj (f := fun (p : X × (ι → F2 × V)) i => ((p.2 i).1, (p.1.1 i).2, (p.2 i).2)) (by is_proj)
  let table (right) := written right univ.toList fun _ => ZeroBits.zeroBits
  refine ⟨fun p => pick fun i => ((table p.2 (p.1 i).1).1, (p.1 i).2, (table p.2 (p.1 i).1).2),
    fun left right ⟨i, j, same⟩ => ?finds, ((writing.bind reading).fromBlank.share picking.computes).mono ?cost⟩
  case cost =>
    simp only [length_toList, card_univ, len_prod, len_F2, count_table]
    nlinarith [Nat.zero_le (Fintype.card κ * len V), Nat.zero_le (Fintype.card ι)]
  have flagged : (table right (left i).1).1 = 1 := (contents right univ.toList _ (left i).1).elim
    (fun ⟨_, _, e⟩ => congrArg Prod.fst e) fun h => absurd same.symm (h.1 j (by simp))
  obtain ⟨i, flagged, picked⟩ := picks (fun i => ((table right (left i).1).1, (left i).2, (table right (left i).1).2))
    ⟨i, flagged⟩
  rcases contents right univ.toList (fun _ => ZeroBits.zeroBits) (left i).1 with ⟨j, key, entry⟩ | ⟨-, empty⟩
  · exact ⟨i, j, key.symm, picked.trans (Prod.ext rfl (congrArg Prod.snd entry :))⟩
  · exact absurd ((congrArg Prod.fst empty).symm.trans flagged) zero_ne_one

end ConstantNoise.Decoding
