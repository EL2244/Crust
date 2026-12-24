import SpnFromLpn.Feistel.Hash
import SpnFromLpn.Feistel.Hybrid
import SpnFromLpn.Feistel.Scrambling

/-!
# The round function looks like an ideal one (Lemmas 8.14 and 9.10)

Put a truly random shuffle before each call of the good tree. An attacker does not notice, and since the hash gives different
queries different addresses, each deck of the target is now fresh. The other trees do no harm.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Equiv Function Set

variable {k : ℕ} {trees : List (KeyedCircuit (Register k ⊕ Fin 4))}

theorem Feistel.sublist_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) :=
  List.sublist_flatten_of_mem (List.mem_map_of_mem h)

theorem Feistel.hash_sublist (hk : 1 ≤ k) (some : trees ≠ []) : (relabel Sum.inl (hash k)).Sublist (shuffleAll trees) := by
  obtain ⟨tree, mem⟩ := List.exists_mem_of_ne_nil _ some
  exact ((List.sublist_append_left ..).trans (sublist_flatMap (hashAndShuffle tree) (List.mem_finRange ⟨0, by omega⟩))).trans
    (sublist_flatMap (fun tree => (List.finRange (3 * k)).flatMap (hashAndShuffle tree)) mem)

theorem roundFunction_valid (trees : List (KeyedCircuit (Register k ⊕ Fin 4))) : ∀ g ∈ roundFunction trees, g.Valid :=
  fun _ h => of_decide_eq_true (List.mem_filter.1 h).2

theorem roundFunction_ne_nil (hk : 1 ≤ k) (some : trees ≠ []) : roundFunction trees ≠ [] := by
  have i : Fin (3 * k) := ⟨0, by omega⟩
  have mem : (⟨(i, 0), (i, 1), (i, 2)⟩ : KeyedGate (Register k)) ∈ hash k :=
    List.mem_flatMap.2 ⟨_, Feistel.mem_wires (i, 2), List.mem_flatMap.2 ⟨_, Feistel.mem_wires (i, 0),
      List.mem_map.2 ⟨_, Feistel.mem_wires (i, 1), rfl⟩⟩⟩
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_append_left _
    ((Feistel.hash_sublist hk some).subset (List.mem_map_of_mem mem)), by simp [KeyedGate.Valid]⟩)

namespace Feistel

theorem run_roundFunction : run (roundFunction trees) = (run (shuffleAll trees)).map (·⁻¹) * run (shuffleAll trees) := by
  rw [roundFunction, run_filter_valid, run_append, run_reverse]

theorem keepsAddress_inl {P Q : Type} (c : KeyedCircuit P) : KeepsAddress (Q := Q) (relabel Sum.inl c) := by
  intro _ mem
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 mem
  simp

theorem run_relabel_inl {P Q W : Type} (E : P ⊕ Q ↪ W) (c : KeyedCircuit P) :
    (run (relabel Sum.inl c)).map (onWires E) = (run c).map (onWires (Embedding.inl.trans E)) := by
  rw [← run_relabel, ← run_relabel, relabel_relabel]
  rfl

theorem shuffleAll_keepsAddress (keeps : ∀ tree ∈ trees, KeepsAddress tree) : KeepsAddress (shuffleAll trees) := by
  intro _ mem
  simp only [shuffleAll, hashAndShuffle, relabel, List.mem_flatMap, List.mem_append, List.mem_map] at mem
  obtain ⟨tree, ht, i, -, ⟨g, -, rfl⟩ | ⟨g, hg, rfl⟩⟩ := mem
  · simp
  · simpa using keeps tree ht g hg

-- The embedding `E` places the control and the target among the wires of the cipher.
variable {A W : Type} (E : Register k ⊕ Register k ↪ W) (e : A ↪ Register k) {Ω : KeyedCircuit (A ⊕ Fin 4)} {S n : ℕ} {ε : ℝ}

/-- The wires of the good tree while it shuffles the `i`th deck. -/
def onDeck (i : Fin (3 * k)) : A ⊕ Fin 4 ↪ W := (e.sumMap (Embedding.sectR i (Fin 4))).trans E

theorem run_hashAndShuffle (i : Fin (3 * k)) : (run (hashAndShuffle (relabel (Sum.map e id) Ω) i)).map (onWires E) =
    (run Ω).map (onWires (onDeck E e i)) * (run (hash k)).map (onWires (Embedding.inl.trans E)) := by
  have placed : (E ∘ Sum.map id (Prod.mk i)) ∘ Sum.map e id = onDeck E e i := funext fun w => by cases w <;> rfl
  rw [← run_relabel, ← run_relabel, ← run_relabel, hashAndShuffle, relabel_append, run_append, relabel_relabel,
    relabel_relabel, relabel_relabel, placed]
  rfl

variable [Fintype A] [Fintype W]

/-- The good tree scrambles one deck. -/
theorem exists_ideal_deck (keeps : KeepsAddress Ω) (good : ShufflesDeck Ω S ε)
    (cheap : AlwaysCheap n ((run (relabel Sum.inl (hash k))).map (onWires E))) (i : Fin (3 * k)) :
    ∃ ν, Hybrid (A ⊕ Fin 4) S ε (1 + n) ((run (hashAndShuffle (relabel (Sum.map e id) Ω) i)).map (onWires E)) ν ∧
      Scrambles (range (Embedding.inl.trans E)) (range fun j => E (.inr (i, j))) (1 / 2 ^ Fintype.card A) ν := by
  let control := range (Embedding.inl.trans E)
  let deck := range fun j => E (.inr (i, j))
  have apart : control ⊆ deckᶜ := by
    rintro _ ⟨p, rfl⟩ ⟨j, h⟩
    exact Sum.inr_ne_inl (E.injective h)
  have treeValues {μ : Law _} (h : ∀ f ∈ μ.support, f ∈ permutesAddress A (Fin 4)) :
      μ.map (onWires (onDeck E e i)) ∈ valuesIn (operations control deck) :=
    onWires_mem_operations (E := onDeck E e i) (C := control) (T := deck) (fun a => ⟨e a, rfl⟩) (fun j => ⟨j, rfl⟩) h
  have hashValues : (run (hash k)).map (onWires (Embedding.inl.trans E)) ∈ valuesIn (operations control deck) := by
    have values := onWires_mem_operations (E := onDeck E (.refl _) i) (C := control) (T := deck) (fun a => ⟨a, rfl⟩)
      (fun j => ⟨j, rfl⟩) (keepsAddress_inl (hash k)).permutes
    rw [run_relabel_inl] at values
    exact values
  rw [run_relabel_inl] at cheap
  rw [run_hashAndShuffle]
  refine ⟨_, (Hybrid.replace _ good).mul (.same cheap), ?_⟩
  rw [mul_map]
  refine ⟨apart, mul_mem (mul_mem (treeValues keeps.permutes) (treeValues randomShuffle_permutesAddress)) hashValues, ?_⟩
  -- The hash separates the addresses, the random shuffle refreshes the deck, and the tree leaves it fresh.
  have fresh : Refreshes (range fun a => E (.inl (e a))) deck 0 _ := randomShuffle_refreshes (onDeck E e i)
  exact ((fresh.stays fun f hf => permutes_compl (treeValues keeps.permutes f hf) (fun _ => id) apart).mul_spreads
    (hash_spreads e (Embedding.inl.trans E))).mono (zero_add _).le

/-- It scrambles any list of decks, one after another. -/
theorem exists_ideal_decks (keeps : KeepsAddress Ω) (good : ShufflesDeck Ω S ε)
    (cheap : AlwaysCheap n ((run (relabel Sum.inl (hash k))).map (onWires E))) (decks : List (Fin (3 * k))) :
    ∃ ν, Hybrid (A ⊕ Fin 4) S ε (decks.length * (1 + n))
        ((run (decks.flatMap (hashAndShuffle (relabel (Sum.map e id) Ω)))).map (onWires E)) ν ∧
      Scrambles (range (Embedding.inl.trans E)) {w | ∃ i ∈ decks, ∃ j, E (.inr (i, j)) = w}
        (decks.length / 2 ^ Fintype.card A) ν := by
  induction decks with
  | nil =>
    rw [List.flatMap_nil, run_nil, one_map]
    exact ⟨1, .same .one, by simpa using Scrambles.one⟩
  | cons i decks ih =>
    obtain ⟨ν, hybrid, scrambles⟩ := ih
    obtain ⟨μ, hybrid', scrambles'⟩ := exists_ideal_deck E e keeps good cheap i
    have target : {w | ∃ i' ∈ i :: decks, ∃ j, E (.inr (i', j)) = w} =
        (range fun j => E (.inr (i, j))) ∪ {w | ∃ i ∈ decks, ∃ j, E (.inr (i, j)) = w} := by
      ext w
      simp
    rw [target, List.flatMap_cons, run_append, mul_map, List.length_cons, Nat.succ_mul decks.length, Nat.cast_succ, add_div]
    exact ⟨ν * μ, hybrid.mul hybrid', scrambles.mul scrambles'⟩

/-- So the first half of the round function scrambles the whole target. -/
theorem exists_ideal_half (hk : 1 ≤ k) (keeps : ∀ tree ∈ trees, KeepsAddress tree) (mem : relabel (Sum.map e id) Ω ∈ trees)
    (good : ShufflesDeck Ω S ε) :
    ∃ ν, Hybrid (A ⊕ Fin 4) S ε (13 * (k * (roundFunction trees).length)) ((run (shuffleAll trees)).map (onWires E)) ν ∧
      Scrambles (range (Embedding.inl.trans E)) (range (Embedding.inr.trans E)) ((3 * k : ℕ) / 2 ^ Fintype.card A) ν := by
  have some := List.ne_nil_of_mem mem
  have long := List.length_pos_iff.2 (roundFunction_ne_nil hk some)
  have cheap {c} (part : List.Sublist c (shuffleAll trees)) :
      AlwaysCheap (2 * (roundFunction trees).length) ((run c).map (onWires E)) := by
    rw [← run_filter_valid, ← run_relabel]
    refine (alwaysCheap_run _).mono (Nat.mul_le_mul_left 2 ?_)
    rw [length_relabel]
    exact ((part.trans (List.sublist_append_left ..)).filter _).length_le
  have values {c} (part : List.Sublist c (shuffleAll trees)) := onWires_mem_operations (E := E)
    (mem_range_self (f := Embedding.inl.trans E)) (mem_range_self (f := Embedding.inr.trans E))
    (KeepsAddress.permutes (c := c) fun g hg => shuffleAll_keepsAddress keeps g (part.subset hg))
  obtain ⟨ν, hybrid, scrambles⟩ := exists_ideal_decks E e
    (fun g hg => by simpa using keeps _ mem _ (List.mem_map_of_mem hg)) good (cheap (hash_sublist hk some)) (List.finRange _)
  have target : {w | ∃ i ∈ List.finRange (3 * k), ∃ j, E (.inr (i, j)) = w} = range (Embedding.inr.trans E) :=
    Set.ext fun w => ⟨fun ⟨i, _, j, h⟩ => ⟨(i, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, List.mem_finRange _, p.2, h⟩⟩
  rw [List.length_finRange] at hybrid scrambles
  rw [target] at scrambles
  obtain ⟨before, after, split⟩ :
      (List.finRange _).flatMap (hashAndShuffle (relabel (Sum.map e id) Ω)) <:+: shuffleAll trees :=
    List.infix_of_mem_flatten (List.mem_map.2 ⟨_, mem, rfl⟩)
  have early : before.Sublist (shuffleAll trees) := split ▸ (List.sublist_append_left ..).trans (List.sublist_append_left ..)
  have late : after.Sublist (shuffleAll trees) := split ▸ List.sublist_append_right ..
  refine ⟨_, ?_, scrambles.among (values late) (values early)⟩
  rw [← split, run_append, run_append, ← mul_assoc (run after), mul_map, mul_map]
  exact (((Hybrid.same (cheap late)).mul hybrid).mul (.same (cheap early))).mono (by nlinarith)

/-- **The round function looks like one that scrambles its target, and that has the same law as its inverse.** -/
theorem exists_ideal_round (hk : 1 ≤ k) (keeps : ∀ tree ∈ trees, KeepsAddress tree) (mem : relabel (Sum.map e id) Ω ∈ trees)
    (good : ShufflesDeck Ω S ε) :
    ∃ ν, Hybrid (A ⊕ Fin 4) S ε (26 * (k * (roundFunction trees).length)) (run (relabel E (roundFunction trees))) ν ∧
      Scrambles (range (Embedding.inl.trans E)) (range (Embedding.inr.trans E)) ((3 * k : ℕ) / 2 ^ Fintype.card A) ν ∧
      ν.map (·⁻¹) = ν := by
  obtain ⟨ν, hybrid, scrambles⟩ := exists_ideal_half E e hk keeps mem good
  refine ⟨ν.map (·⁻¹) * ν, ?_, ?_, by rw [mul_map_inv]; rfl⟩
  · have backward := hybrid.inv
    simp only [Law.map_map, ← map_inv] at backward
    rw [run_relabel, run_roundFunction, mul_map, Law.map_map]
    exact (backward.mul hybrid).mono (by omega)
  · simpa only [mul_one] using scrambles.among (inv_mem_operations scrambles.values) (one_mem _)

end Feistel
end SpnFromLpn
