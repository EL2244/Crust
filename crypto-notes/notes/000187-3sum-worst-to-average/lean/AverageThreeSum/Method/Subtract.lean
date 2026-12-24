import AverageThreeSum.Cost.OneSided
import AverageThreeSum.Method.Copies
import AverageThreeSum.Method.Solvers
import MerklePuzzles.Method.Subtract

/-!
# Counting and subtracting (Propositions 6.6 and 7.5)

The cost of a round has the two terms of (2.1): counting the candidates of every block, and listing the zeros of every
copy of every piece. Only the count depends on the problem.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter Matrix
set_option synthInstance.maxSize 2000

variable [Scale] [Model] {X Y B G J P : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {a b g j k s L : ℝ}
  [∀ N, Stored (B N)] [∀ N, Numbered (B N)] [∀ N, Fintype (B N)] [Index B] [Count B b]
  [∀ N, Stored (G N)] [∀ N, Numbered (G N)] [∀ N, Fintype (G N)] [Index G] [Count G g]
  [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J] [Count J j] [Sized J 0]

open Classical in
/-- Have a list made for each pair `(b, g)`. For each `b` and `j`, count the lists that contain `j` and in which it
passes a test. -/
theorem Prints.tally {A : ∀ N, Y N → Law (Set (J N))} {u : ∀ N, X N → B N × G N → Y N} (h : Prints L A) (hu : Fast a u)
    (test : ∀ N, X N → B N × G N → J N → Prop) (ht : Local test) (listing : b + g + L ≤ a) (blocks : b + j ≤ a) :
    Samples a fun N x => (Law.pi fun c => A N (u N x c)).map fun listed (k : B N × J N) =>
      ∑ g, if k.2 ∈ listed (k.1, g) ∧ test N x (k.1, g) k.2 then 1 else (0 : ℕ) := by
  obtain ⟨length, list, _, _, cost, same⟩ := h
  have lists := Samples.each hu cost
  have _ {Z : ℕ → Type} [∀ N, Stored (Z N)] : Local fun N (_ : Z N) => False := .const_prop False
  have recorded := (Local.id.snd.fast (lists.input.prod lists.output) lists.output).record
    (fun N p c (o : Option (J N)) => o.elim False fun j => test N p.1 c j) (by locality) listing blocks
  have counts := recorded.step fun N _ total (k : B N × J N) => total (k.1, some k.2)
  have counted := lists.map (counts.of_eq fun N p => by congr!) (g := fun N x l (k : B N × J N) =>
    ∑ g, if (∃ i, l (k.1, g) i = some k.2) ∧ test N x (k.1, g) k.2 then 1 else (0 : ℕ))
  refine counted.of_eq fun N x => ?_
  simp only [← same, Law.pi_map, Law.map_map]
  congr!

variable {C : Type} [∀ N, AddCommGroup (J N)] [∀ N, AddCommGroup (P N)] [∀ N, Stored (P N)] [∀ N, Numbered (P N)]
  [∀ N, Finite (P N)] [Index P] [Stored C] [Numbered C] [Fintype C] [Index fun _ => C]
  {H : ∀ N, Hypergraph (J N) C (P N)} {q D κ d₀ : ℕ → ℕ} [∀ N, Fact (q N).Prime] [Param q] [Small q] [Param D] [Small D]
  [copies : Grows (fun N => q N ^ D N) k] [Param κ] [Small κ] [Param d₀] [Small d₀] {good : Set ℕ} [input : Sized X s]

set_option quotPrecheck false
local notation "Hash" N:max => Fin (D N + κ N) → Fin (d₀ N) → ZMod (q N)
local notation "Piece" N:max => Table C (P N) (Fin (D N + κ N) → ZMod (q N))
local notation "Masks" N:max => Fin (D N) → Piece N

/-- The cost of a round, once the entries have been hashed. -/
theorem samples_maskAndSubtract [Count P L] {list : ∀ N, Piece N → Law (Set (J N))} (cost : Prints L list)
    (place : Local fun N (p : C × J N) => (H N).place p.1 p.2) (w : ∀ N, X N → B N × G N → Piece N) (hw : Local w)
    (counter : Fast a fun N (p : X N × Masks N) (k : B N × J N) =>
      ∑ g, if shorten (fun i => (H N).sum (p.2 i) k.2) ((H N).sum (w N p.1 (k.1, g)) k.2) = 0 then 1 else (0 : ℕ))
    (listing : b + g + k + L ≤ a) (blocks : max s (b + j) ≤ a) :
    Samples a fun N x => maskAndSubtract (H N) (list N) (w N x) := by
  obtain ⟨_, _, _, _⟩ : 0 ≤ b ∧ 0 ≤ g ∧ 0 ≤ k ∧ 0 ≤ L := ⟨Count.nonneg B, Count.nonneg G, copies.nonneg, cost.nonneg⟩
  -- Write out every copy of every piece, and count the listed zeros of the masked copies in each block.
  have tables : Fast a fun N (p : X N × Masks N) (c : B N × G N × (Fin (D N) → ZMod (q N))) =>
    copy (w N p.1 (c.1, c.2.1)) p.2 c.2.2 := Fast.of_local (by unfold copy; locality)
  have found := cost.tally tables
    (fun N p c j => c.2.2 ≠ 0 ∧ copy ((H N).sum (w N p.1 (c.1, c.2.1)) j) (fun i => (H N).sum (p.2 i) j) c.2.2 = 0)
    (by unfold copy; locality) (by exponents) (by exponents)
  -- Compare these numbers with the numbers of candidates.
  have compared := (counter.comp (Local.id.fst.fast (found.input.prod found.output) found.input)).step
    (fun N p total (k : B N × J N) => Nondegenerate (fun i => (H N).sum (p.1.2 i) k.2) ∧ p.2 k = total k)
    (by unfold Nondegenerate; locality)
  have round := found.map compared (g := fun N p zeros (k : B N × J N) =>
    Nondegenerate (fun i => (H N).sum (p.2 i) k.2) ∧ zeros k =
      ∑ g, if shorten (fun i => (H N).sum (p.2 i) k.2) ((H N).sum (w N p.1 (k.1, g)) k.2) = 0 then 1 else 0)
  refine Samples.draw (round.of_eq fun N p => ?_)
  rw [Law.map_map]
  unfold Cleared
  congr!

/-- **Count and subtract.** The input `x` is cut into the pieces `w x (b, g)`. Suppose that, given a linear map to `κ`
coordinates for each hyperedge, we can count the sums in each block that this map sends to zero. Suppose also that
accidents of the hash are rare, and that we can afford to list the zeros of `q ^ D` copies of every piece. Then we can
clear the blocks that contain no solution. -/
theorem ListsZeros.clears [Nonempty C] (lists : ListsZeros good H (fun N => Fin (D N + κ N) → ZMod (q N)) L)
    (place : Local fun N (p : C × J N) => (H N).place p.1 p.2)
    (w : ∀ N, X N → B N × G N → Table C (P N) (Fin (d₀ N) → ZMod (q N))) (hw : Local w)
    (counter : Fast a fun N (p : X N × (J N → Matrix (Fin (κ N)) (Fin (d₀ N)) (ZMod (q N)))) (k : B N × J N) =>
      ∑ g, if p.2 k.2 *ᵥ (H N).sum (w N p.1 (k.1, g)) k.2 = 0 then 1 else (0 : ℕ))
    (rare : ∀ᶠ N in atTop, 16 * count (G N) ≤ q N ^ (D N + κ N))
    (listing : b + g + k + L ≤ a := by exponents) (blocks : max s (b + j) ≤ a := by exponents) :
    Clears good a fun N x (k : B N × J N) => ∃ g, (H N).sum (w N x (k.1, g)) k.2 = 0 := by
  obtain ⟨_, list, ε, cost, negligible, complete⟩ := lists
  obtain ⟨_, _, _, _⟩ : 0 ≤ b ∧ 0 ≤ g ∧ 0 ≤ k ∧ 0 ≤ L := ⟨Count.nonneg B, Count.nonneg G, copies.nonneg, cost.nonneg⟩
  -- Hashing and shortening together are one linear map for each hyperedge.
  have candidates := counter.call fun N (p : (X N × Hash N) × Masks N) =>
    (p.1.1, fun j => Matrix.of fun c l =>
      reduce (Fin.castAdd (κ N)) (fun i => (H N).sum (p.2 i) j) (fun c => p.1.2 c l) (Fin.natAdd (D N) c))
  have round : Samples a fun N x => oneRound (H N) (list N) (w N x) := by
    refine Samples.draw (samples_maskAndSubtract cost place
      (fun N (p : X N × Hash N) g e => Matrix.of p.2 *ᵥ w N p.1 g e) (by locality) ?_ listing (by exponents))
    refine candidates.of_eq fun N p => funext fun k => Finset.sum_congr rfl fun g _ => if_congr ?_ rfl rfl
    exact Eq.congr_left (funext fun c => by rw [sum_hashed, shorten, reduce_mulVec]; rfl)
  refine ⟨_, round, fun N x k => never_cleared _ _ _, ?_⟩
  -- Missed zeros and accidents each spoil a block with probability at most 1/16.
  have missed := negligible.mul (Index.param (J := fun N => G N × (Fin (D N) → ZMod (q N)))).poly
  filter_upwards [complete, rare, missed.eventually_le (p := 1 / 16) (by norm_num)]
    with N complete rare missed mem x k no
  have accidents : (Fintype.card (G N) : ℝ) * (1 / Fintype.card (Fin (D N + κ N) → ZMod (q N))) ≤ 1 / 16 := by
    rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul, mul_comm,
      card_eq_count, card_eq_count]
    exact_mod_cast rare
  rw [← card_eq_count] at missed
  linarith [(complete mem).often_cleared (w N x) (not_exists.1 no)]

end AverageThreeSum
