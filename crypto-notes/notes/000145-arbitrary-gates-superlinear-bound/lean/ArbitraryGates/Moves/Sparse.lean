import ArbitraryGates.Moves.SendReceive
import ArbitraryGates.Moves.Columnsort
import ArbitraryGates.Moves.Gather

/-! # Few long words (Lemma 10.5)

A send-receive over a whole array costs L⁶ times more than we can afford, so we apply it to only one part in L⁶ of the
places. An array is *light* if it has few senders and receivers. They are then gathered in a list that is L⁶ times
shorter than the array. The other arrays are few, and they are gathered whole.

The paper's program rejects if too many places are flagged. Ours promises a total weight of 1 only when they are few,
which is all that is used. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G L N b c h l m n r w u : ℕ} {J I κ ω T : Type} [Fintype J] [Fintype I]

/-- The senders and the receivers of one array. -/
abbrev Mail (J I κ ω : Type) : Type := (J → Bool × κ × ω) × (I → Bool × κ)

/-- The number of flagged senders and receivers. -/
def Mail.volume (x : Mail J I κ ω) : ℕ := flagged x.1 + flagged x.2

/-- Every flagged receiver has its answer in `z`. -/
def Mail.Delivered (x : Mail J I κ ω) (z : I → Bool × ω) : Prop := ∀ i, (x.2 i).1 → Receives x.1 (x.2 i).2 (z i)

theorem sum_flagged {α : Type} [Fintype T] (x : T × J → Bool × α) : ∑ t, flagged (fun j => x (t, j)) = flagged x := by
  simp only [flagged, card_filter, Fintype.sum_prod_type]

/-- Markov's inequality. -/
theorem card_heavy_mul_le [Fintype T] (load : T → ℕ) {_ : DecidablePred fun t => ¬load t ≤ n} :
    (univ.filter fun t => ¬load t ≤ n).card * n ≤ ∑ t, load t := by
  rw [card_filter, sum_mul]
  exact sum_le_sum fun t _ => by split_ifs <;> omega

variable [Strings κ] [Strings ω]

/-- A circuit of linear size tells whether an array is light. -/
theorem Mail.hasCirc_light (n : ℕ) :
    HasCirc (fun x : Mail J I κ ω => sparsity * x.volume ≤ n) (16 * (Fintype.card J + Fintype.card I)) := by
  have count : HasCirc (fun x : Mail J I κ ω => bin (Fintype.card J + Fintype.card I) x.volume)
      (10 * (Fintype.card J + Fintype.card I)) := by
    unfold Mail.volume flagged
    gates
  have test := Circ.at_most _ (n / sparsity) count fun x =>
    (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans_lt Nat.lt_two_pow_self
  exact (Circ.of_iff test fun x => by rw [Nat.le_div_iff_mul_le sparsity_pos, mul_comm]).mono (by omega)

/-- A light array of `m` places needs a send-receive only on `n` slots. -/
theorem Mail.light
    (tool : Solves O N (fun _ => True)
      (fun (x : (Fin n → Bool × κ × ω) × (Fin n → κ)) (z : Fin n → Bool × ω) => ∀ i, Receives x.1 (x.2 i) (z i)) c)
    (large : 4 ≤ n) (slots : n ≤ m) (senders : Fintype.card J ≤ m) (receivers : Fintype.card I ≤ m)
    (short : len κ + len ω + 1 < u) (guesses : O.guessPrice ≤ u) :
    Solves O N (fun x : Mail J I κ ω => sparsity * x.volume ≤ n) Mail.Delivered (c + 2 ^ 27 * (m * u)) := by
  have gather := Solves.gather (N := N) (α := κ × ω) large slots senders (by lengths; omega) guesses
  have ask := Solves.sparsely tool large slots receivers (by omega) (by lengths; omega) guesses
  refine (((gather.start (s := 0) fun x : Mail J I κ ω => x.1).next (s := 0) ask fun p => (p.2, p.1.2)).weaken ?_
    fun x few => ?_).le (by omega)
  · rintro x z ⟨gathered, same, received⟩ i flag
    simpa only [Receives, ne_eq, ← not_exists, exists_comm (β := ω), same] using received i flag
  · rw [Mail.volume, Nat.mul_add] at few
    exact ⟨Nat.le_of_add_right_le few, fun _ _ => Nat.le_of_add_left_le few⟩

/-- **Lemma 10.5.** About one place in L¹² may send or receive, at O(u) for each place. -/
theorem Sorter.sendsFew (S : Sorter O G b w u) (T : Type) [Fintype T] (power : L = 2 ^ l) (large : 6 * l + 30 ≤ b)
    (longer : b + 6 * l ≤ r) (bounded : r < 2 * (L * b)) (short : r < w) (arrays : Fintype.card T = L ^ 6 * n)
    (many : 4 ≤ n) (batch : G ∣ n * 2 ^ (r - b)) (few : 2 * (sparsity * L ^ 6) ^ 2 * h ≤ Fintype.card T * 2 ^ r) :
    SendsFew O T r w h (10 ^ 10 * (Fintype.card T * 2 ^ r * u)) := by
  intro J I κ ω _ _ _ _ senders receivers keys words
  have price := S.words
  have pos : 0 < L ^ 6 := by rw [power]; positivity
  have : Nonempty T := Fintype.card_pos_iff.1 (arrays ▸ Nat.mul_pos pos (by omega))
  -- A light array is gathered in `2 ^ s` slots.
  obtain ⟨s, hs⟩ : ∃ s, r = l * 6 + s := ⟨r - l * 6, by omega⟩
  have shorter : 2 ^ r = L ^ 6 * 2 ^ s := by rw [hs, power, pow_add, pow_mul]
  have inSlots := S.longer (N := L ^ 6 * n) (r := s + 1) power (by omega) (by omega) (by omega) (by omega) <|
    batch.trans ⟨2, by rw [power, ← pow_mul, mul_comm _ n, mul_assoc, mul_assoc, ← pow_add, ← pow_succ]; congr 2; omega⟩
  have inArrays := S.longer (N := n) (r := r + 1) power (by omega) (by omega) bounded short <|
    batch.trans (mul_dvd_mul_left n (pow_dvd_pow 2 (by omega)))
  have light : Solves O (L ^ 6 * n) (fun x : Mail J I κ ω => sparsity * x.volume ≤ 2 ^ s) Mail.Delivered
      (9 * 10 ^ 8 * (2 ^ r * u)) :=
    (Mail.light (u := 3 * u) (inSlots.sendReceive _ _ κ ω 2 two_pos (by lengths; omega) (by omega) (by omega))
      (two_pow_le (a := 2)) two_pow_le senders receivers (by omega) (by linarith [S.guesses])).le
      (by rw [shorter, pow_succ 2 s]; linarith [Nat.zero_le (L ^ 6 * 2 ^ s * u)])
  have any : Solves O n (fun _ : Mail J I κ ω => True) Mail.Delivered (L ^ 6 * (9 * 10 ^ 8 * (2 ^ r * u))) :=
    (((inArrays.sendReceive J I κ ω 1 one_pos (by omega) (by omega) (by omega)).start (s := 0)
      fun x : Mail J I κ ω => (x.1, fun i => (x.2 i).2)).weaken (fun _ _ received i _ => received i) fun _ h => h).le
      (by rw [pow_succ 2 r]; linarith [Nat.zero_le (L ^ 6 * 2 ^ r * u)])
  have all := Solves.light_and_heavy (u := 8 * (2 ^ r * u)) ((Mail.hasCirc_light _).mono (by cost))
    ⟨(fun _ => (false, blank _), fun _ => (false, blank _)), by simp [Mail.volume, flagged]⟩ light any arrays pos many
    (Nat.lt_of_add_one_le (by cost)) (by cost [S.guesses]) (by omega)
  refine (all.start fun (x : (T × J → Bool × κ × ω) × (T × I → Bool × κ)) t =>
    (fun j => x.1 (t, j), fun i => x.2 (t, i))).output (fun p i => p.2 i.1 i.2)
    (fun x z delivered i => delivered i.1 i.2) ?_
  -- Few arrays are heavy.
  rintro x ⟨fewSenders, fewReceivers⟩
  replace few : sparsity * (sparsity * (h + h)) ≤ n * 2 ^ s :=
    Nat.le_of_mul_le_mul_left (by rw [arrays, shorter] at few; linarith) (Nat.mul_pos pos pos)
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ few) (Nat.two_pow_pos s)
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ((card_heavy_mul_le _).trans ?_)
  simp only [← mul_sum, Mail.volume, sum_add_distrib, sum_flagged]
  gcongr

end ArbitraryGates
