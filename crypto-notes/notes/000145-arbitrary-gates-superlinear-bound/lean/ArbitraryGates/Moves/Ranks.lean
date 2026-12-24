import ArbitraryGates.Moves.SendReceive

/-! # Ranks (Lemma 10.2)

This is counting sort. An array is too long to be sorted by the level below, so we cut it into *intervals* that fill
half a group. The rank of an item is its rank in its interval, plus an *offset* that depends only on the interval and
the key. There are so few keys that gates can add up all offsets, and that each interval can look up its own in a
table. (The paper hands out the offsets by a second sort and scan.) -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G N B T a b d w u : ℕ}

namespace CountingSort

/-! ## Ranks from intervals -/

/-- The address of the place `p` in the interval `t`. -/
def address (intervals : T * 2 ^ a = 2 ^ B) : Fin T × Word a ≃ Word B :=
  (((Equiv.refl _).prodCongr (binEquiv a).symm).trans finProdFinEquiv).trans ((finCongr intervals).trans (binEquiv B))

theorem num_address (intervals : T * 2 ^ a = 2 ^ B) (t : Fin T) (p : Word a) :
    num (address intervals (t, p)) = num p + 2 ^ a * t := num_bin (Fin.isLt _)

/-- The number of keys that are smaller than `κ`. -/
def below (key : Word a → ℕ) (κ : ℕ) : ℕ := (univ.filter fun p => key p < κ).card

/-- The number of items in other intervals that come before an item of the interval `t` with the key `κ`. -/
def offset (key : Fin T → Word a → ℕ) (t : Fin T) (κ : ℕ) : ℕ :=
  (∑ s, if s < t then below (key s) (κ + 1) else 0) + ∑ s, if t < s then below (key s) κ else 0

theorem rank_eq_offset_add (intervals : T * 2 ^ a = 2 ^ B) (key : Word B → ℕ) (t : Fin T) (p : Word a) :
    rank key (address intervals (t, p)) =
      offset (fun s q => key (address intervals (s, q))) t (key (address intervals (t, p))) +
        rank (fun q => key (address intervals (t, q))) p := by
  have earlier {s t : Fin T} (q p : Word a) (lt : s < t) : num q + 2 ^ a * s < num p + 2 ^ a * t := by
    linarith [num_lt q, Nat.zero_le (num p), Nat.mul_le_mul_left (2 ^ a) (show s.val + 1 ≤ t from lt)]
  have own (n : ℕ) : n = ∑ s, if s = t then n else 0 := by simp
  rw [own (rank _ p), offset, ← sum_add_distrib, ← sum_add_distrib, rank, card_filter, ← (address intervals).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  simp only [rank, below, card_filter, num_address]
  rcases lt_trichotomy s t with lt | rfl | gt
  · rw [ite_eq_left lt, ite_eq_right lt.not_gt, ite_eq_right lt.ne]
    exact sum_congr rfl fun q _ => if_congr (by have := earlier q p lt; omega) rfl rfl
  · simp only [lt_irrefl, ite_false, ite_true, Nat.zero_add, Nat.add_lt_add_iff_right]
  · rw [ite_eq_right gt.not_gt, ite_eq_left gt, ite_eq_right gt.ne', Nat.zero_add]
    exact sum_congr rfl fun q _ => if_congr (by have := earlier p q gt; omega) rfl rfl

/-! ## Adding up the offsets -/

/-- For each entry of a list, the sum of the entries in front of it. -/
def prefixSums (B : ℕ) (x : Fin T → Word b) (t : Fin T) : Word B := bin B (∑ s, if s < t then num (x s) else 0)

/-- For each entry of a list, the sum of the entries behind it. -/
def suffixSums (B : ℕ) (x : Fin T → Word b) (t : Fin T) : Word B := bin B (∑ s, if t < s then num (x s) else 0)

theorem bin_num_bin_add (m n : ℕ) : bin B (num (bin B m) + n) = bin B (m + n) :=
  num_injective (by simp only [num_bin_eq_mod, Nat.mod_add_mod])

theorem hasCirc_prefixSums : HasCirc (fun x : Fin T → Word b => prefixSums B x) (T * (5 * B)) := by
  let add (z : Word B × Word b) := bin B (num z.1 + num z.2)
  refine (hasCirc_scan (step := add) (by unfold add; gates) (bin B 0)).congr fun x => funext fun ⟨t, inside⟩ => ?_
  induction t with
  | zero => simp [prefixSums, scan, Fin.lt_def]
  | succ t ih =>
    have last : t < T := by omega
    have new : num (x ⟨t, last⟩) = ∑ s, if s = ⟨t, last⟩ then num (x s) else 0 := by simp
    simp only [scan, dite_eq_left last, ← ih last, add, prefixSums, bin_num_bin_add]
    rw [new, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega

theorem hasCirc_suffixSums : HasCirc (fun x : Fin T → Word b => suffixSums B x) (T * (5 * B)) := by
  have backwards : HasCirc (fun (x : Fin T → Word b) (t : Fin T) => prefixSums B (fun s => x s.rev) t.rev)
    (T * (5 * B)) := by gates [hasCirc_prefixSums]
  refine backwards.congr fun x => funext fun t => congrArg (bin B) ?_
  exact Fintype.sum_bijective _ Fin.rev_bijective _ _ fun s => by simp only [Fin.rev_lt_rev, Fin.rev_rev]

/-- Each interval says how many of its keys are below each number. From this, gates compute the tables of offsets. -/
theorem exists_offsets (T B b : ℕ) (keys : d < a) : ∃ tables : (Fin T → Word a → Word b) → Word d → Fin T → Word B,
    HasCirc tables (15 * (2 ^ d * (T * B))) ∧ ∀ (key : Fin T → Word a → ℕ) counts,
      (∀ t κ, num (counts t κ) = below (key t) (num κ)) → ∀ κ t, tables counts κ t = bin B (offset key t (num κ)) := by
  refine ⟨fun counts κ t => bin B (num (prefixSums B (fun s => counts s (bin a (num κ + 1))) t) +
    num (suffixSums B (fun s => counts s (bin a (num κ))) t)), ?_, fun key counts value κ t => ?_⟩
  · gates [hasCirc_prefixSums, hasCirc_suffixSums]
    linarith
  · have fits : num κ + 1 < 2 ^ a := Nat.lt_of_le_of_lt (num_lt κ) (Nat.pow_lt_pow_right one_lt_two keys)
    refine num_injective ?_
    simp only [prefixSums, suffixSums, value, num_bin fits, num_bin (Nat.lt_of_succ_lt fits)]
    simp only [num_bin_eq_mod, ← Nat.add_mod, offset]

theorem below_num {κ : ℕ} (le : κ ≤ 2 ^ a) : below (fun p : Word a => num p) κ = κ := by
  have := sum_ind_num_lt le
  simp only [ind_eq_ite, sum_boole] at this
  exact_mod_cast this

end CountingSort

open CountingSort

/-! ## The program -/

/-- An interval is ranked together with one *header* for each key, which stands in front of it. The rank of a header
tells how many items have a smaller key. -/
theorem Sorter.interval_ranks (S : Sorter O G (a + 1) w u) (keys : d ≤ a) :
    Solves O G (fun _ => True)
      (fun (key : Word a → Word d) (z : (Word a → Word (a + 1)) × (Word a → Word (a + 1))) =>
        (∀ κ, num (z.1 κ) = below (fun p => num (key p)) (num κ)) ∧ ∀ p, num (z.2 p) = rank (fun p => num (key p)) p)
      (10 ^ 4 * (2 ^ a * u)) := by
  have ⟨_, _, _, _, _⟩ := S
  have halves : 2 * 2 ^ a = 2 ^ (a + 1) := by omega
  have widen {k : ℕ} (x : Word k) (le : k ≤ a) : num (bin (a + 1) (num x)) = num x :=
    num_bin ((num_lt x).trans_le two_pow_le)
  have ranked := (S.ranking le_rfl).start (s := 0) fun (key : Word a → Word d) i =>
    if ((address halves).symm i).1 = 0 then bin (a + 1) (num ((address halves).symm i).2)
    else bin (a + 1) (num (key ((address halves).symm i).2))
  -- Subtract the number of headers that come first.
  refine ranked.output (s := 100 * (2 ^ a * (a + 1))) (fun (key, r) =>
      (fun κ => bin (a + 1) (num (r (address halves (0, κ))) - num (bin (a + 1) (num κ))),
        fun p => bin (a + 1) (num (r (address halves (1, p))) - num (bin (a + 1) (num (key p) + 1)))))
    ?_ (by simp) (by gates [Circ.subtractor (a + 1)]; cost) (by cost [halves.symm])
  rintro key _ rfl
  have difference (r : Word (a + 1)) (n : ℕ) : num (bin (a + 1) (num r - n)) = num r - n :=
    num_bin (Nat.sub_lt_of_lt (num_lt r))
  simp only [difference]
  simp only [num_ranks, rank_eq_offset_add, offset, Fin.sum_univ_two, Equiv.symm_apply_apply]
  refine ⟨fun κ => ?_, fun p => ?_⟩
  · have headers : rank (fun q : Word a => num q) κ = num κ := rank_eq_of_order (r := id) (by simp; omega) κ
    simp [widen, keys, headers]
  · have fits : num (key p) + 1 ≤ 2 ^ a := (num_lt _).trans_le two_pow_le
    simp [widen, keys, below_num fits, num_bin (show num (key p) + 1 < 2 ^ (a + 1) by omega)]

/-- **Lemma 10.2.** The ranks in an array of `2 ^ B` places cost a constant number of sorts within groups. -/
theorem Sorter.array_ranks (S : Sorter O G b w u) (longer : b ≤ B) (short : B ≤ w) (keys : d + 2 ≤ b)
    (batch : G ∣ N * 2 ^ (B - b)) :
    Solves O N (fun _ => True) (fun (key : Word B → Word d) r => r = ranks key) (10 ^ 5 * (2 ^ B * u)) := by
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  obtain ⟨T, pos, intervals, batch⟩ : ∃ T, 0 < T ∧ T * 2 ^ a = 2 ^ B ∧ G ∣ N * Fintype.card (Fin T) :=
    ⟨2 ^ (B - a), Nat.two_pow_pos _, Nat.pow_sub_mul_pow 2 (by omega),
      batch.trans (Nat.mul_dvd_mul_left N (by rw [Fintype.card_fin]; exact Nat.pow_dvd_pow 2 (by omega)))⟩
  have : Nonempty (Fin T) := ⟨⟨0, pos⟩⟩
  have words := S.words
  have few : 2 ^ d ≤ 2 ^ a := two_pow_le
  obtain ⟨tables, circuit, offsets⟩ := exists_offsets T B (a + 1) (show d < a by omega)
  -- Rank each interval, add up the offsets, let each item look up its own, and add the two numbers.
  have counted := ((S.interval_ranks (d := d) (by omega)).each (Fin T) batch).start (s := 0)
    fun (key : Word B → Word d) t p => key (address intervals (t, p))
  have lookups := (S.lookup (Word a) (Word d) (Word B) (by lengths; omega) (by lengths; omega)).each (Fin T) batch
  have program := counted.also (s := 15 * (2 ^ d * (T * B))) lookups fun (key, z) t =>
    (fun κ => tables (fun s => (z s).1) κ t, fun p => key (address intervals (t, p)))
  rw [← intervals]
  refine program.output (fun (_, z, found) i =>
    let (t, p) := (address intervals).symm i
    bin B (num (found t p) + num ((z t).2 p))) ?_ (by simp) (by gates) (by cost [intervals.symm, pow_succ 2 a])
  rintro key ⟨z, found⟩ ⟨counts, lookedUp⟩
  dsimp only at counts lookedUp
  refine funext ((address intervals).surjective.forall.2 fun (t, p) => ?_)
  simp only [Equiv.symm_apply_apply, lookedUp, offsets _ _ fun t => (counts t).1, (counts t).2, bin_num_bin_add, ranks,
    rank_eq_offset_add]

end ArbitraryGates
