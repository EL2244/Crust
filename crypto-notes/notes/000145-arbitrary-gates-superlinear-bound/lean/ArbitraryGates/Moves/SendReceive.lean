import ArbitraryGates.Moves.Ranking
import ArbitraryGates.Background.Scan

/-! # What sorting within groups is good for (Sections 9.2 and 10.2)

Two sorts give the ranks of the keys. Two sorts and a scan give a send-receive, and hence look-ups in a table.

The paper's send-receive rejects if two senders or two receivers have the same key. Ours never rejects: any number of
receivers may ask for a key, and each gets one of the words that are offered under it. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G N b d n w u : ℕ}

/-- Sort by key and place, and send each new place back to the old one. -/
theorem Sorter.ranking (S : Sorter O G b w u) (keys : d ≤ b) :
    Solves O G (fun _ => True) (fun (key : Word b → Word d) r => r = ranks key) (10 ^ 3 * (2 ^ b * u)) := by
  obtain ⟨sort, pos, short, words, -⟩ := S
  refine ((Solves.start (sort 2 (d + b) (Word b) two_pos (by omega) (by cost))
      fun (key : Word b → Word d) p => (bin (d + b) (num (key (bin b p)) * 2 ^ b + p), bin b p)).next
    (sort 1 b (Word b) one_pos (by omega) (by cost)) fun z p => ((z.2 p).2, bin b p)).output
    (fun z i => (z.2 ⟨num i, num_lt i⟩).2) ?_
  rintro key _ ⟨_, ⟨⟨σ, rfl⟩, sorted⟩, ⟨τ, rfl⟩, back⟩
  refine eq_ranks_of_order fun i j earlier => ?_
  have carry {x y : ℕ} (i : Word b) (lt : x < y) : x * 2 ^ b + num i < y * 2 ^ b := by
    linarith [num_lt i, Nat.mul_le_mul_right (2 ^ b) (show x + 1 ≤ y from lt)]
  have fits (i : Word b) : num (key i) * 2 ^ b + num i < 2 ^ (d + b) := pow_add 2 d b ▸ carry i (num_lt _)
  simp only [comp_apply, num_bin (Fin.isLt _)]
  refine sorted.reflect_lt ?_
  simp only [comp_apply, undo_of_sorted (σ := σ) back, bin_num, num_bin (fits _)]
  rcases earlier with lt | ⟨same, lt⟩
  · exact (carry i lt).trans_le (Nat.le_add_right _ _)
  · rw [same]; omega

/-- A send-receive within each group. -/
theorem Sorter.sendReceive (S : Sorter O G b w u) (J I κ ω : Type) [Fintype J] [Fintype I] [Strings κ] [Strings ω]
    (k : ℕ) (pos : 0 < k) (room : Fintype.card J + Fintype.card I ≤ 2 ^ b) (keys : len κ ≤ k * b)
    (words : len ω ≤ k * w) :
    Solves O G (fun _ => True)
      (fun (x : (J → Bool × κ × ω) × (I → κ)) (z : I → Bool × ω) => ∀ i, Receives x.1 (x.2 i) (z i))
      (10 ^ 3 * (2 ^ b * (k * u))) := by
  obtain ⟨sort, _, short, _, -⟩ := S
  have places : Fintype.card I ≤ 2 ^ b := by omega
  obtain ⟨place⟩ : Nonempty (J ⊕ I ↪ Fin (2 ^ b)) := Embedding.nonempty_of_card_le (by simpa using room)
  have byKey := sort (4 * k) (len κ + 1) (Word b × Bool × κ × ω) (by omega) (by cost) (by cost)
  have byPlace := sort (2 * k) b (Bool × ω) (by omega) (by cost) (by cost)
  refine ((Solves.start byKey _ (hasCirc_lineUp place)).next byPlace _
    (hasCirc_copyForward.comp (Circ.snd Circ.id))).output (fun z i => (z.2 (place (.inr i))).2) ?_
  rintro x _ ⟨_, ⟨⟨σ, rfl⟩, sorted⟩, ⟨τ, rfl⟩, back⟩
  exact sort_scan_sort place x sorted back

/-- Each of the places `I` looks up an entry of a table. -/
theorem Sorter.lookup (S : Sorter O G b w u) (I κ ω : Type) [Fintype I] [Strings κ] [Fintype κ] [Strings ω]
    (room : Fintype.card κ + Fintype.card I ≤ 2 ^ b) (words : len ω ≤ w) :
    Solves O G (fun _ => True) (fun (x : (κ → ω) × (I → κ)) (z : I → ω) => z = fun i => x.1 (x.2 i))
      (2 * 10 ^ 3 * (2 ^ b * u)) := by
  have ⟨_, _, _, _, _⟩ := S
  have keys : len κ ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 (by rw [card_strings κ] at room; omega)
  have places : Fintype.card I ≤ 2 ^ b := by omega
  refine ((S.sendReceive κ I κ ω 1 one_pos room (by omega) (by omega)).start
    fun x : (κ → ω) × (I → κ) => (fun key => (true, key, x.1 key), x.2)).output (fun z i => (z.2 i).2)
    fun x z received => funext fun i => ?_
  have := received i
  unfold Receives at this
  split_ifs at this
  · obtain ⟨key, entry⟩ := this
    simp only [Prod.mk.injEq, true_and] at entry
    exact entry.2.symm.trans (congrArg _ entry.1)
  · exact absurd rfl (this (x.2 i) _)

/-- Any function of fewer than `b` bits can be applied at all places, because each group can hold its table. -/
theorem Sorter.table (S : Sorter O G b w u) (ι : Type) [Fintype ι] [Nonempty ι] {κ ω : Type} [Strings κ] [Strings ω]
    (f : κ → ω) (groups : Fintype.card ι = n * 2 ^ b) (batch : G ∣ N * n) (short : len κ < b) (words : len ω ≤ w) :
    Solves O N (fun _ => True) (fun (x : ι → κ) z => z = fun i => f (x i)) (10 ^ 4 * (Fintype.card ι * u)) := by
  have ⟨_, _, _, _, _⟩ := S
  have := Fintype.ofFinite κ
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  -- Half of each group holds the table, and the other half holds arguments.
  have half : ι ≃ Fin (n * 2) × Fin (2 ^ b) := Fintype.equivOfCardEq (by rw [groups]; lengths; ring)
  have : Nonempty (Fin (n * 2)) := Nonempty.map (fun i => (half i).1) inferInstance
  have room : Fintype.card κ + Fintype.card (Fin (2 ^ b)) ≤ 2 ^ (b + 1) := by
    have := Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ short)
    rw [card_strings κ, Fintype.card_fin]
    omega
  have lookups := ((S.lookup _ κ ω room words).each (N' := N) (Fin (n * 2))
    (by simpa [← mul_assoc] using batch.mul_right 2)).le (c' := 4000 * (Fintype.card ι * u))
    (by rw [groups, Fintype.card_fin]; exact le_of_eq (by ring))
  refine (lookups.start fun (x : ι → κ) g => (f, fun p => x (half.symm (g, p)))).output
    (fun z i => z.2 (half i).1 (half i).2) fun x z found => ?_
  simp only [found, Prod.mk.eta, Equiv.symm_apply_apply]

end ArbitraryGates
