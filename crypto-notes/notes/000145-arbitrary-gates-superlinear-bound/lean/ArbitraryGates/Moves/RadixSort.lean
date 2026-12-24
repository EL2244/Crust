import ArbitraryGates.Moves.Ranking

/-! # Sorting by routing (Lemma 9.4)

The level below can rank a group only by one short digit. Radix sort takes the digits of a key in turn, beginning with
the lowest, and finds the place of each item in the sorted order. It moves nothing but digits and addresses. The long
words move only once, at the end, in pieces that fit into a pass. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G L b d n p : ℕ}

/-- The items have distinct places, and an item with a smaller key has an earlier place. -/
def InOrder (key : Word b → ℕ) (place : Word b → Word b) : Prop :=
  Bijective place ∧ ∀ i j, key i < key j → num (place i) < num (place j)

/-- Two numbers are compared by their highest digit, and by their lower digits if there is a tie. -/
theorem highest_digit_decides {x y m k : ℕ} (pos : 0 < m) (lt : x % (m * k) < y % (m * k)) :
    x / m % k < y / m % k ∨ x / m % k = y / m % k ∧ x % m < y % m := by
  rw [Nat.mod_mul, Nat.mod_mul] at lt
  rcases lt_trichotomy (x / m % k) (y / m % k) with less | tie | greater
  · exact .inl less
  · exact .inr ⟨tie, by rw [tie] at lt; omega⟩
  · have := Nat.mul_le_mul_left m (show y / m % k + 1 ≤ x / m % k from greater)
    have := Nat.mod_lt y pos
    rw [Nat.mul_add] at *
    omega

namespace Router

private theorem sizes (R : Router O G L b d p) : 0 < L ∧ d ≤ b ∧ b ≤ L * b ∧ b < p := by
  have base := R.base_pos
  obtain ⟨-, -, digits, pos, words, -⟩ := R
  have addresses : b ≤ L * b := Nat.le_mul_of_pos_left b base
  exact ⟨base, digits ▸ Nat.le_mul_of_pos_left d (by omega), addresses, by omega⟩

/-- **One digit takes three passes.** Send each digit to the place of its item, rank the digits there, and send the
ranks back. They are the new places, in the order of the digits and then of the old places. -/
theorem next_digit (R : Router O G L b d p) :
    Solves O G (fun x : (Word b → Word b) × (Word b → Word d) => Bijective x.1)
      (fun (old, digit) (new : Word b → Word b) => Bijective new ∧ ∀ i j,
        num (digit i) < num (digit j) ∨ num (digit i) = num (digit j) ∧ num (old i) < num (old j) →
          num (new i) < num (new j))
      (100 * (2 ^ b * p)) := by
  obtain ⟨-, _, _, _⟩ := R.sizes
  have there := (R.permute (Word d × Word b) (by lengths; omega)).start (s := 0)
    fun x : (Word b → Word b) × (Word b → Word d) => (x.1, fun i => (x.2 i, i))
  have ranked := there.also (s := 0) R.ranking fun z q => (z.2 q).1
  have back := ranked.next (s := 0) (R.permute (Word b) (by lengths; omega)) fun z => (fun q => (z.2.1 q).2, z.2.2)
  refine (back.weaken ?_ ?_).le
  · rintro ⟨old, digit⟩ new ⟨⟨moved, r⟩, ⟨⟨bijective, arrived⟩, value⟩, -, returned⟩
    obtain rfl : r = ranks fun q => (moved q).1 := value
    dsimp only at arrived
    obtain rfl : new = (ranks fun q => (moved q).1) ∘ old := funext fun i => by simpa [arrived] using returned (old i)
    refine ⟨(ranks_bijective _).comp bijective, fun i j earlier => ?_⟩
    simpa only [comp_apply, num_ranks, rank_lt_rank, arrived] using earlier
  · refine fun x bijective => ⟨⟨bijective, fun _ _ => trivial⟩, fun y ⟨⟨_, arrived⟩, _⟩ => ?_⟩
    exact Finite.surjective_iff_bijective.1 fun i => ⟨x.1 i, congrArg Prod.snd (arrived i)⟩

/-- **Radix sort** finds the order of the items by the lowest `n` digits of their keys. -/
theorem radix_sort (R : Router O G L b d p) (l n : ℕ) :
    Solves O G (fun _ => True) (fun key : Word b → Word l => InOrder fun i => num (key i) % 2 ^ (d * n))
      ((n + 1) * (100 * (2 ^ b * p))) := by
  induction n with
  | zero =>
    refine ((R.next_digit.start (s := 0) fun _ => (id, 0)).weaken ?_ fun _ _ => bijective_id).le (by omega)
    exact fun _ _ h => ⟨h.1, by simp [Nat.mod_one]⟩
  | succ n sorted =>
    have program := sorted.next (s := 0) R.next_digit fun z => (z.2, fun i => bin d (num (z.1 i) / 2 ^ (d * n)))
    refine (program.weaken ?_ fun _ _ => ⟨trivial, fun _ h => h.1⟩).le (by linarith)
    rintro key new ⟨old, lower, bijective, order⟩
    refine ⟨bijective, fun i j lt => order i j ?_⟩
    rw [Nat.mul_succ, Nat.pow_add] at lt
    simp only [num_bin_eq_mod]
    exact (highest_digit_decides (Nat.two_pow_pos _) lt).imp_right (.imp_right (lower.2 i j))

/-- A word that consists of `n` pieces is permuted in `n` passes. -/
theorem permute_in_pieces (R : Router O G L b d p) (ω : Type) [Strings ω] (pos : 0 < n)
    (fits : len ω ≤ n * (64 * (L * b))) :
    Solves O G (fun x : (Word b → Word b) × (Word b → ω) => Bijective x.1)
      (fun x (y : Word b → ω) => ∀ i, y (x.1 i) = x.2 i) (10 * (2 ^ b * (n * p))) := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  obtain ⟨-, -, -, _⟩ := R.sizes
  have passes := (R.permute (Word (64 * (L * b))) (len_word _).le).each (Fin n) (dvd_mul_right G _)
  refine (passes.start (s := 0) fun (x : (Word b → Word b) × (Word b → ω)) c =>
    (x.1, fun i => recode (Fin n → Word (64 * (L * b))) (x.2 i) c)).output (s := 0)
    (fun z q => recode ω fun c => z.2 c q) (fun x y moved i => ?_) (fun _ h _ => h) (by gates)
    (by cost [fits.trans (Nat.mul_le_mul_left n R.words)])
  exact (congrArg _ (funext fun c => (moved c).2 i)).trans (recode_recode (by simpa using fits) _)

/-- **Lemma 9.4.** A key of `b` bits has `4 * L` digits, and a long word has `2 * L` pieces. So a sort takes O(L)
passes. -/
theorem sorter (R : Router O G L b d p) : Sorter O G b (128 * L * (L * b)) (10 ^ 4 * (L * p)) := by
  have ⟨_, _, digits, pos, words, guesses⟩ := R
  obtain ⟨_, -, -, _⟩ := R.sizes
  have price : L * b ≤ p := by omega
  refine ⟨fun k l ω _ _ keys fits => ?_, pos, by cost, by cost, by cost⟩
  have all (key : Word l) : num key % 2 ^ (d * (4 * L * k)) = num key :=
    Nat.mod_eq_of_lt ((num_lt key).trans_le (two_pow_le (keys.trans_eq (by rw [digits]; ring))))
  have order := (R.radix_sort l (4 * L * k)).start (s := 0)
    fun (x : Fin (2 ^ b) → Word l × ω) i => (x ((binEquiv b).symm i)).1
  have moved := order.next (s := 0) (R.permute_in_pieces (n := 3 * L * k) (Word l × ω) (by positivity) (by cost))
    fun z => (z.2, fun i => z.1 ((binEquiv b).symm i))
  refine moved.output (s := 0) (fun z q => z.2 (binEquiv b q)) ?_ fun _ _ => ⟨trivial, fun _ h => h.1⟩
  rintro x y ⟨place, ⟨bijective, order⟩, arrived⟩
  -- The item at the place `q` has come from `origin q`.
  obtain ⟨origin, came⟩ : ∃ origin : Fin (2 ^ b) ≃ Word b, ∀ q, binEquiv b q = place (origin q) :=
    ⟨(binEquiv b).trans (Equiv.ofBijective place bijective).symm,
      fun _ => ((Equiv.ofBijective place bijective).apply_symm_apply _).symm⟩
  simp only [came, arrived]
  refine ⟨⟨origin.trans (binEquiv b).symm, rfl⟩, fun q q' le => Nat.le_of_not_lt fun lt => ?_⟩
  have value (q : Fin (2 ^ b)) : num (place (origin q)) = q := came q ▸ num_bin q.2
  have := order (origin q') (origin q) (by simpa only [all] using lt)
  rw [value, value] at this
  exact this.not_ge le

end Router

end ArbitraryGates
