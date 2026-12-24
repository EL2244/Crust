import ArbitraryGates.Bets.Luck
import ArbitraryGates.Bets.Tables

/-! # Bet on the common bits (Sections 5.1 and 7.2)

Once we have bet on the common bits, each output is a shallow decision tree. A tree is not a narrow gate, since it can
depend on exponentially many variables. Its copies can still share their work, if we also bet on how many of them reach
each node. Sorted by their nodes, the copies then occupy known places, so the wiring determines the variable that each
of them probes.

The paper bets once, on the numbers at the leaves. Here each round makes its own bet and sorts the copies back, so that
the rounds can be chained by induction on the depth. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {I V : Type} {d k q r : ℕ}

/-- The sorted lists of `n` nodes of depth `k`. -/
abbrev SortedNodes (n k : ℕ) : Type := {node : Fin n → Word k // Monotone fun p => num (node p)}

/-- A sorted list is determined by one count for each node. -/
theorem card_sortedNodes_le [Fintype (SortedNodes (2 ^ q) k)] :
    Fintype.card (SortedNodes (2 ^ q) k) ≤ 2 ^ ((q + 1) * 2 ^ k) := by
  let upTo (a : SortedNodes (2 ^ q) k) (z : Word k) : Finset (Fin (2 ^ q)) := univ.filter fun p => num (a.1 p) ≤ num z
  have le (a b : SortedNodes (2 ^ q) k) (same : ∀ z, (upTo a z).card = (upTo b z).card) (p) :
      num (b.1 p) ≤ num (a.1 p) :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone b.2).1 <|
      ((Tuple.lt_card_le_iff_apply_le_of_monotone a.2).2 le_rfl).trans_eq (same (a.1 p))
  have small (a z) : (upTo a z).card < 2 ^ (q + 1) :=
    (card_le_univ _).trans_lt (by simpa using Nat.pow_lt_pow_succ one_lt_two)
  refine (Fintype.card_le_of_injective (fun a z => Fin.mk _ (small a z)) fun a b same => ?_).trans (by simp [pow_mul])
  have same (z) : (upTo a z).card = (upTo b z).card := congrArg Fin.val (congrFun same z)
  exact Subtype.ext (funext fun p => num_injective (le_antisymm (le b a (fun z => (same z).symm) p) (le a b same p)))

theorem exists_first_probe [Nonempty V] {f : (V → Bool) → Bool} (h : HasDecisionTree f (d + 1)) :
    ∃ (v : V) (rest : Bool → (V → Bool) → Bool), (∀ b, HasDecisionTree (rest b) d) ∧ ∀ x, f x = rest (x v) x := by
  obtain ⟨_ | ⟨v, next⟩, depth, rfl⟩ := h
  · exact ⟨Classical.arbitrary V, fun _ _ => _, fun _ => .const _, fun _ => rfl⟩
  · exact ⟨v, fun b => (next b).eval, fun b => ⟨_, by have := DecisionTree.depth_next_lt v next b; omega, rfl⟩,
      fun _ => rfl⟩

variable [Fintype I] [Fintype V]

/-- The values of the variables `V` in `2 ^ q` copies, and the node of depth `k` that each copy has reached in each of
the trees `I`. -/
abbrev Descent (I V : Type) (q k : ℕ) : Type := (Word q → V → Bool) × (I → Word q → Word k)

/-- **One round.** In every tree, every copy probes the variable at its node. -/
theorem hasCircGiven_probes (probe : I → Word k → V) (short : k ≤ q) :
    HasCircGiven (fun (x : Descent I V q k) i u => x.1 u (probe i (x.2 i u)))
      ((3 * Fintype.card I + Fintype.card V) * (2 ^ q * lookupGates q)) ((q + 1) * 2 ^ k * Fintype.card I) := by
  classical
  obtain ⟨fetch, fetching, fetched⟩ := exists_fetch q
  -- A record holds a node and the index of a copy. We bet on the nodes of the sorted records.
  let records (x : Descent I V q k) (i : I) := sortByKey fun p => (x.2 i (binEquiv q p), binEquiv q p)
  refine ⟨I → SortedNodes (2 ^ q) k, inferInstance,
    fun bet x i => fetch (fun p => ((records x i p).2, x.1 (records x i p).2 (probe i ((bet i).1 p))), id),
    ?few, fun bet => ?cheap, fun x => ?right⟩
  case few =>
    rw [Fintype.card_fun, pow_mul]
    exact Nat.pow_le_pow_left card_sortedNodes_le _
  case cheap =>
    have sorting : HasCirc records (Fintype.card I * (2 ^ q * lookupGates q)) := HasCirc.pi_const fun i => by
      refine ((hasCirc_sortByKey q k (Word q)).comp (t := 0) (by gates)).mono ?_
      rw [lookupGates, pow_three]
      cost [q.le_add_right 1]
    -- The values of one variable in all copies form a table.
    have probing := (hasCirc_many_tables q fun p : I × Fin (2 ^ q) => probe p.1 ((bet p.1).1 p.2)).comp (t := 0)
      (f := fun y : Descent I V q k × (I → Fin (2 ^ q) → Word k × Word q) => (y.1.1, fun p => (y.2 p.1 p.2).2))
      (by gates)
    have returning : HasCirc
      (fun (y : (Descent I V q k × (I → Fin (2 ^ q) → Word k × Word q)) × (I × Fin (2 ^ q) → Bool)) i =>
        fetch (fun p => ((y.1.2 i p).2, y.2 (i, p)), id)) (Fintype.card I * (2 ^ q * lookupGates q)) := by gates
    exact (sorting.share (probing.share returning)).mono (by lengths; linarith)
  case right =>
    refine ⟨fun i => ⟨fun p => (records x i p).1, Batcher.sort_monotone (fun item : Word k × Word q => num item.1) _⟩,
      funext₂ fun i u => ?_⟩
    obtain ⟨σ, sorted⟩ : ∃ σ : Equiv.Perm (Fin (2 ^ q)), records x i = _ := Batcher.sort_perm _ _
    simp only [sorted]
    rw [fetched _ _ u (σ.symm ((binEquiv q).symm u)) ((binEquiv q).injective.comp σ.injective)] <;> simp

/-- **All rounds.** The copies are at nodes `z` that have subtrees `g i z` of depth `d` below them. -/
theorem hasCircGiven_trees [Nonempty V] {D : ℕ} (short : D ≤ q) (g : I → Word k → (V → Bool) → Bool)
    (depth : k + d = D) (shallow : ∀ i z, HasDecisionTree (g i z) d) :
    HasCircGiven (fun (x : Descent I V q k) u i => g i (x.2 i u) (x.1 u))
      ((d + 1) * ((3 * Fintype.card I + Fintype.card V) * (2 ^ q * lookupGates q)))
      (d * ((q + 1) * 2 ^ D * Fintype.card I)) := by
  induction d generalizing k with
  | zero =>
    -- The values at the leaves form a table.
    have leaf (i z x) : g i z x = g i z fun _ => false := by
      obtain ⟨_ | _, depth, same⟩ := shallow i z
      exacts [by rw [← same]; rfl, absurd depth (Nat.not_succ_le_zero _)]
    have tables := HasCirc.pi_const (f := fun (x : Descent I V q k) i u => g i (x.2 i u) fun _ => false) fun i =>
      (hasCirc_fixed_table (r := q) (fun z => g i z fun _ => false) (by lengths; omega)).comp_proj
        ((IsProj.apply i).comp IsProj.id.snd)
    have transpose : HasCirc (fun (y : I → Word q → Bool) u i => y i u) 0 := by gates
    refine (HasCircGiven.of_circuit (transpose.comp tables)).finish (fun x => funext₂ fun u i => leaf _ _ _) ?_
      (Nat.zero_le _)
    simp only [Nat.zero_add, Nat.one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ d ih =>
    -- The answer to the probe becomes one more bit of the name of the node.
    choose probe rest shallower split using fun i z => exists_first_probe (shallow i z)
    have later := ih (fun i (z : Word (k + 1)) => rest i (Fin.tail z) (F2.toBool (z 0))) (by omega)
      fun _ _ => shallower _ _ _
    refine ((hasCircGiven_probes (q := q) probe (by omega)).next later
      fun y => (y.1.1, fun i u => Fin.cons (if y.2 i u then 1 else 0) (y.1.2 i u))).finish
      (fun x => funext₂ fun u i => ?_) (by linarith) ?_
    · rw [split]
      cases h : x.1 u (probe i (x.2 i u)) <;> simp [h, F2.toBool]
    · rw [Nat.succ_mul d, Nat.add_comm]
      gcongr <;> omega

/-- **The bet on the common bits.** The bets on the nodes are made once for all `2 ^ q` copies, so they hardly matter if
there are many more copies than nodes. -/
theorem HasProbes.lucky {α β : Type} [Bits α] [Finite α] [Nonempty α] [Strings β] {f : α → β} (h : HasProbes f r d)
    (pos : 0 < len α) (short : d ≤ q) :
    Lucky (copies (Word q) f) ((d + 1) * ((3 * len β + len α) * (2 ^ q * lookupGates q)))
      (2 ^ q * r + d * ((q + 1) * 2 ^ d * len β)) := by
  have : Nonempty (Idx α) := Fintype.card_pos_iff.1 (by rwa [card_idx])
  obtain ⟨trees, shallow, right⟩ := hasProbes_iff.1 h
  have roots := HasCircGiven.of_circuit (Circ.const (α := Word q → Idx α → Bool) (0 : Idx β → Word q → Word 0))
  have cheap (y) := roots.next
    (hasCircGiven_trees short (fun i (_ : Word 0) x => trees y x i) d.zero_add fun i _ => shallow y i) fun p => p
  simpa only [card_word, card_idx, Nat.zero_add] using Lucky.of_bets (U := Word q) (r := r) trees (by simp) right cheap

end ArbitraryGates
