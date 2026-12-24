import CircuitBounds.Basics.Switches
import CircuitBounds.Generators.Independent
import CircuitBounds.Masking.Circuit
import CircuitBounds.Masking.Parameters
import CircuitBounds.Switching
/-!
# One layer of masking (Section 11), and the switching lemma for circuits

The masked circuit replaces each node of `U` by a row of copies. One copy has the true value and the others are decoys. The
pointer to the true copy is the sum of `2k + 1` shares, made by independent generators, and is never computed.

* `Rounds`, `Edges`, `EdgeGates`: how a value is moved from one pointer to another.
* `Values`, `Wires`, `Circuit`: the masked circuit and its size. Fixing the keys gives back τ_f(U).
* `Locality`, `Indices`: a gate involves at most two indices, and for every other index it reads one cell.
* `Records`: the key of a single index makes all the pointers and decoys random.

So each term of a `k`-DNF misses an index, and the terms that miss the same index see a random restriction.

The paper also notes that τ_f(U') and τ_f(U) are equisatisfiable. The lower bound does not use this. Here the constants of
the circuit are seed bits, so `U'` may compute more than `U`.
Where the paper asks for sizes of at most `2ⁿ`, we need only `2ʰ`.
-/
noncomputable section
namespace CircuitBounds
namespace Masking

/-- **Every term misses an index**, if each variable involves at most two of the `2k + 1` indices. -/
theorem exists_missed_index {V : Type} {k : ℕ} (first second : V → Option (Fin (2 * k + 1))) (θ : Term V) :
    ∃ i, θ.length ≤ k → ∀ v b, .lit v b ∈ θ → first v ≠ some i ∧ second v ≠ some i := by
  classical
  by_cases narrow : θ.length ≤ k
  case neg => exact ⟨0, fun h => (narrow h).elim⟩
  let involved : Atom V → Finset (Fin (2 * k + 1))
    | .const _ => ∅
    | .lit v _ => {(first v).getD 0, (second v).getD 0}
  have few := Finset.card_biUnion_le_card_mul θ.toFinset involved 2 fun a _ => by
    cases a
    exacts [Nat.zero_le _, Finset.card_le_two]
  have := θ.toFinset_card_le
  obtain ⟨i, -, missed⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := θ.toFinset.biUnion involved) (t := .univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  refine ⟨i, fun _ v b mem => ?_⟩
  constructor <;> exact fun h => missed (Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 mem, by simp [involved, h]⟩)

/-- To bound a probability, fix all keys but one. -/
theorem pr_le_of_other_keys {q : ℕ} {Ω : Type} [Finite Ω] [Nonempty Ω] (i : Fin q) {E : (Fin q → Ω) → Prop} {ε : ℝ}
    (h : ∀ ω, ((unif Ω).pr fun κ => E (Function.update ω i κ)) ≤ ε) : (unif (Fin q → Ω)).pr E ≤ ε := by
  rw [unif_fun, Law.pr_pi_update _ i]
  exact Law.ex_le_const _ h

end Masking

open Masking in
/-- **Lemma 10.2, the switching lemma for circuits.** There is a circuit `U'`, larger than `U` by a factor `O((hk)⁵)`, such
that a random projection turns τ_f(U') into τ_f(U), and any `k`-DNF into a disjunction of `2k + 1` shallow trees. -/
theorem switching_lemma : ∃ C₀ : ℕ, ∀ {n h k : ℕ} (U : SeededCircuit n), 0 < h → n ≤ h → h ≤ k → k ≤ 21 * h ^ 2 →
    C₀ * (h * k) ^ 5 * U.size ≤ 2 ^ h →
    ∃ U' : SeededCircuit n, U'.size ≤ C₀ * (h * k) ^ 5 * U.size ∧ ∀ f, ∃ μ, Switches μ (U'.tau f) (U.tau f) k h := by
  obtain ⟨C, generators⟩ := exists_independent_bits
  -- The record of a cell will take `m + 8k + 10 ≤ 274k` queries.
  obtain ⟨D₀, becomesSimple⟩ := Switching.group_becomes_simple 274
  obtain ⟨C₀, large, small⟩ := size_le C D₀
  refine ⟨C₀, fun {n h k} U hpos nh hk kh fits => ?_⟩
  -- Mask `U` with `2k + 1` shares and `O(k)` copies.
  obtain ⟨m, manyCopies, fewCopies⟩ := exists_positions (k := k) (by omega)
  obtain ⟨Key, _, _, G, independent, circuit⟩ := generators n (D₀ * h ^ 4 * k ^ 2) (Bit (2 * k + 1) m)
  let L : Layer U (2 * k + 1) m Key := ⟨G⟩
  obtain ⟨U', size, projections⟩ := (L.build_circuit (by omega) circuit).toDisguise
  refine ⟨U', size.trans (small hpos nh hk kh U.size_pos fewCopies (by simp; ring)), fun f => ?_⟩
  -- The projection fixes the keys at random.
  obtain ⟨ρ, reduces, wires⟩ := projections f
  refine ⟨law ρ, fun _ mem => ?_, fun F narrow => ?_⟩
  · obtain ⟨κ, -, rfl⟩ := Law.mem_support_map.1 mem
    exact reduces κ
  -- Group the terms by an index that they miss, and fix the keys `ω` of the other indices.
  choose wire involvesTwo values using wires
  choose first second reads using involvesTwo
  choose group missed using exists_missed_index first second
  refine ⟨group, fun i => (pr_law ρ _).trans_le (pr_le_of_other_keys i fun ω => ?_)⟩
  have room : 256 * k * U.size ≤ 2 ^ h := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul large
    ((Nat.le_mul_of_pos_left k hpos).trans (Nat.le_self_pow (by omega) _)))) fits
  have roomForCopies : 256 * k ≤ 256 * k * U.size := Nat.le_mul_of_pos_right _ U.size_pos
  have roomForSites : 2 * U.size ≤ 256 * k * U.size := Nat.mul_le_mul_right _ (by omega)
  have := U.size_pos
  have := m.lt_two_pow_self
  -- The key of index `i` makes the records random (Lemma 11.5), and each variable reads one cell (Lemma 11.4).
  refine becomesSimple (A := Input n) (G := Site U) (Pos := Pos m) hpos hk kh
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) nh) (by rw [Fintype.card_fin]; omega)
    (by rw [card_pos]; omega) (by rwa [card_pos]) L.string _ independent ((L.strings ω).records_are_fresh i (by omega))
    (U.tau f) (fun κ => ρ (Function.update ω i κ)) (fun κ => (L.strings (Function.update ω i κ)).freeCell f) _
    (fun θ mem => narrow θ mem.1) ?_
  rintro θ ⟨mem, rfl⟩ z b literal
  obtain ⟨notFirst, notSecond⟩ := missed θ (narrow θ mem) z b literal
  obtain ⟨R, gives⟩ := reads z _ notFirst notSecond ω f z.1
  refine ⟨R, fun κ => ?_⟩
  simp only [values, ← L.strings_update]
  exact gives _ fun l ne => Function.update_of_ne ne ..

end CircuitBounds
