import SmallMemory.Parties.HashTime

/-!
# Bob recomputes his secrets from the seed

He can follow one card through the shuffle without looking at the others, so any row of any table takes time `poly(n)`.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography

/-! ## The shuffle as a loop -/

/-- Where card `x` is after `j` stages. Stage `j` moves the first `M / 2 ^ j` cards. -/
def cardAfter (coins : ShuffleCoins) (rounds M x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 =>
    let y := cardAfter coins rounds M x j
    if y < M / 2 ^ j then (stage coins (M / 2 ^ j) rounds y).val else y

theorem val_lt_of_pos {M : ℕ} (pos : 0 < M) (a : ZMod M) : a.val < M := @ZMod.val_lt M ⟨pos.ne'⟩ a

theorem cardAfter_lt (coins : ShuffleCoins) (rounds : ℕ) {M x : ℕ} (lt : x < M) (j : ℕ) : cardAfter coins rounds M x j < M := by
  induction j with
  | zero => exact lt
  | succ j ih =>
    rw [cardAfter]
    split_ifs with moves
    exacts [(val_lt_of_pos (Nat.zero_lt_of_lt moves) _).trans_le (Nat.div_le_self _ _), ih]

theorem shuffle_eq_cardAfter (coins : ShuffleCoins) (rounds : ℕ) {M x : ℕ} (lt : x < M) :
    shuffle coins rounds M x = cardAfter coins rounds M x (M.log2 + 1) := by
  have (j : ℕ) : shuffle coins rounds M x =
      let y := cardAfter coins rounds M x j
      if y < M / 2 ^ j then shuffle coins rounds (M / 2 ^ j) y else y := by
    induction j with
    | zero => simp [cardAfter, lt]
    | succ j ih =>
      rw [ih, cardAfter, pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases moves : cardAfter coins rounds M x j < M / 2 ^ j
      · simp only [ite_eq_left moves]
        rw [shuffle]
      · simp only [ite_eq_right moves]
        rw [ite_eq_right (by omega)]
  simpa [Nat.div_eq_of_lt Nat.lt_log2_self] using this (M.log2 + 1)

/-! ## Running times -/

variable {α : Type} {e : α → Tree} {n h t v M x : α → ℕ} {H : ∀ a, Hash (n a)} {z : ∀ a, Word (n a)}

theorem btime_size (hn : PTime e n) (hh : PTime e h) (ht : BTime e t) : BTime e fun a => size (n a) (h a) (t a) := by polytime

theorem ptime_tuple {words : ∀ a, List (Word (n a))} (hn : PTime e n) (hw : PTime e words) : PTime e fun a => tuple (words a) := by
  unfold tuple
  ptime

theorem ptime_rowInput {tokens : ∀ a, List (Word (n a))} (hn : PTime e n) (ht : BTime e t) (hv : BTime e v) (hx : BTime e x)
    (htokens : PTime e tokens) : PTime e fun a => rowInput (t a) (v a) (x a) (tokens a) := by
  simp only [rowInput, List.map]
  polytime [ptime_tuple, ptime_bin]

theorem hashTime_seedInput (numbers : α → List ℕ) (hn : PTime e n) (hz : PTime e z)
    (hnumbers : PTime e fun a => (numbers a).map Binary.mk := by simp only [List.map]; polytime) :
    HashTime e H fun a => H a (seedInput (z a) (numbers a)) := by
  have : PTime e fun a => (numbers a).map (bin (n a ^ 2)) :=
    PTime.congr (f := fun a => ((numbers a).map Binary.mk).map fun b => bin (n a ^ 2) b.val) (by polytime [ptime_bin])
      fun _ => by rw [List.map_map]; rfl
  exact hashTime_query hn (ptime_tuple hn (by polytime))

/-- One round of swap-or-not takes three queries: two for the round key, and one for the bit. -/
theorem hashTime_swapOrNot [∀ a, NeZero (M a)] {r : α → ℕ} (hn : PTime e n) (hz : PTime e z) (ht : BTime e t) (hv : BTime e v)
    (hM : BTime e M) (hr : BTime e r) (hx : BTime e x) :
    HashTime e H fun a =>
      let coins := shuffleCoins (H a) (z a) (t a) (v a) (M a) (r a)
      Binary.mk (swapOrNot coins.1 coins.2 (x a)).val := by
  have key : HashTime e H fun a => Binary.mk (shuffleCoins (H a) (z a) (t a) (v a) (M a) (r a)).1 :=
    ((hashTime_seedInput (H := H) (fun a => [1, t a, v a, M a, r a, 0]) hn hz).pair
      (hashTime_seedInput (fun a => [1, t a, v a, M a, r a, 1]) hn hz)).apply
      (fun a y => Binary.mk ((num y.1.2 + 2 ^ n a ^ 2 * num y.2.2 : ℕ) : ZMod (M a))) (by polytime [btime_num])
  refine key.bind (fun a key => Binary.mk (swapOrNot key.val (shuffleCoins (H a) (z a) (t a) (v a) (M a) (r a)).2 (x a)).val) ?_
  exact (hashTime_seedInput (e := ext e fun a => Binary (ZMod (M a))) (H := fun p => H p.1)
    (fun p => [2, t p.1, v p.1, M p.1, r p.1, ((max (x p.1 : ZMod (M p.1)).val (p.2.val - x p.1).val : ℕ) : ZMod (M p.1)).val])
    hn.weaken hz.weaken).apply (fun p y => Binary.mk (if decide (y.1 0 = 1) then p.2.val - x p.1 else x p.1).val) (by polytime)

theorem hashTime_stage [∀ a, NeZero (M a)] {rounds : α → ℕ} (hn : PTime e n) (hz : PTime e z) (ht : BTime e t) (hv : BTime e v)
    (hM : BTime e M) (hrounds : PTime e rounds) (hx : BTime e x) :
    HashTime e H fun a => Binary.mk (stage (shuffleCoins (H a) (z a) (t a) (v a)) (M a) (rounds a) (x a)).val :=
  hashTime_loop (x := fun a r => (stage (shuffleCoins (H a) (z a) (t a) (v a)) (M a) r (x a)).val)
    (fun a r y => let coins := shuffleCoins (H a) (z a) (t a) (v a) (M a) r; (swapOrNot coins.1 coins.2 y).val)
    (fun _ _ => by simp [stage]) (fun _ _ => (ZMod.val_lt _).le) hrounds hM (by simp only [stage]; polytime)
    (hashTime_swapOrNot hn.weaken.weaken hz.weaken.weaken ht.weaken.weaken hv.weaken.weaken hM.weaken.weaken
      (by polytime) (by polytime))

theorem hashTime_shuffle {rounds : α → ℕ} (hn : PTime e n) (hz : PTime e z) (ht : BTime e t) (hv : BTime e v)
    (hM : BTime e M) (hrounds : PTime e rounds) (hx : BTime e x) (lt : ∀ a, x a < M a) :
    HashTime e H fun a => Binary.mk (shuffle (shuffleCoins (H a) (z a) (t a) (v a)) (rounds a) (M a) (x a)) := by
  simp only [fun a coins rounds => shuffle_eq_cardAfter coins rounds (lt a)]
  refine hashTime_loop (x := fun a => cardAfter (shuffleCoins (H a) (z a) (t a) (v a)) (rounds a) (M a) (x a))
    (fun a j y =>
      if y < M a / 2 ^ j then (stage (shuffleCoins (H a) (z a) (t a) (v a)) (M a / 2 ^ j - 1 + 1) (rounds a) y).val else y)
    (fun a j => ite_congr rfl (fun moves => by rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt moves)]) fun _ => rfl)
    (fun a j => (cardAfter_lt _ _ (lt a) j).le) hM.log2.succ hM hx ?_
  exact (hashTime_stage (e := ext (ext e fun _ => ℕ) fun _ => Binary ℕ) (H := fun p => H p.1.1)
    (M := fun p => M p.1.1 / 2 ^ p.1.2 - 1 + 1) (x := fun p => p.2.val) hn.weaken.weaken hz.weaken.weaken ht.weaken.weaken
    hv.weaken.weaken (by polytime) hrounds.weaken.weaken (by polytime)).apply
    (fun p y => Binary.mk (if p.2.val < M p.1.1 / 2 ^ p.1.2 then y.val else p.2.val)) (by polytime)

theorem hashTime_token (hn : PTime e n) (hz : PTime e z) (ht : BTime e t) (hv : BTime e v) (hx : BTime e x) :
    HashTime e H fun a => (H a (seedInput (z a) [0, t a, v a, x a])).2 :=
  (hashTime_seedInput (fun a => [0, t a, v a, x a]) hn hz).apply fun _ y => y.2

variable (hn : PTime e n) (hh : PTime e h) (hz : PTime e z) {i : ∀ a, ZMod (size (n a) (h a) (t a))}
include hn hh hz

theorem hashTime_content (ht : BTime e t) (hv : BTime e v) (hi : BTime e i) :
    HashTime e H fun a => (Secrets.ofSeed (H a) (z a)).content (t a) (v a) (i a) := by
  have names : BTime e fun a => size (n a) (h a) (t a + 1) := by polytime
  have name : HashTime e H fun a => Binary.mk ((Secrets.ofSeed (H a) (z a)).name (t a) (v a) (i a)).val :=
    (hashTime_shuffle (H := H) (rounds := fun a => 8 * n a ^ 2) hn hz ht hv names (by ptime) hi.zmodVal fun a =>
      (ZMod.val_lt _).trans_le (by simp [size, add_mul])).apply
      (fun a y => Binary.mk (y.val : ZMod (size (n a) (h a) (t a + 1))).val) (by polytime)
  exact name.bind (fun a name => (bin (n a + 1) name.val, (H a (seedInput (z a) [0, t a, v a, name.val])).2))
    ((hashTime_token (e := ext e fun _ => Binary ℕ) (H := fun p => H p.1) hn.weaken hz.weaken ht.weaken hv.weaken
      (.val .var)).apply (fun p token => (bin (n p.1 + 1) p.2.val, token)) (by polytime [ptime_bin]))

theorem hashTime_validInput {d : ∀ a, Fin 4 → Str (n a + 1)} (ht : BTime e t) (hv : BTime e v) (hd : PTime e d) (hi : BTime e i) :
    HashTime e H fun a => (Secrets.ofSeed (H a) (z a)).validInput (t a) (v a) (fun ℓ => num (d a ℓ)) (i a) := by
  have cases {n h} (H : Hash n) (z t v) (d : Fin 4 → ZMod (size n h t)) (i) : (Secrets.ofSeed H z).validInput t v d i =
      rowInput t v i.val
        (if t = 0 then [] else List.ofFn fun ℓ => (H (seedInput z [0, t - 1, 4 * v + ℓ.val, (i + d ℓ).val])).2) := by
    cases t <;> rfl
  have tokens := hashTime_ofFn (H := H) (.const 4)
    (f := fun a ℓ => (H a (seedInput (z a) [0, t a - 1, 4 * v a + ℓ.val, (i a + num (d a ℓ)).val])).2)
    (hashTime_token hn.weaken hz.weaken (by polytime) (by polytime) (by polytime [btime_num, btime_size]))
  exact (tokens.apply (fun a tokens => rowInput (t a) (v a) (i a).val (if t a = 0 then [] else tokens))
    (by polytime [ptime_rowInput])).congr fun _ => cases ..

/-- **One row of a table takes polynomial time.** -/
theorem hashTime_table {d : ∀ a, Fin 4 → Str (n a + 1)} (ht : BTime e t) (hv : BTime e v) (hd : PTime e d) (hi : BTime e i) :
    HashTime e H fun a => (Secrets.ofSeed (H a) (z a)).table (H a) (t a) (v a) (fun ℓ => num (d a ℓ)) (i a) :=
  ((hashTime_hash hn (hashTime_validInput (H := H) hn hh hz ht hv hd hi)).pair (hashTime_content (H := H) hn hh hz ht hv hi)).apply
    (fun a (y : Output (n a) × Output (n a)) => y.1 + y.2) (by polytime)

theorem hashTime_key {names : ∀ a, Fin (n a) → Str (n a + 1)} (hnames : PTime e names) :
    HashTime e H fun a => H a ((Secrets.ofSeed (h := h a) (H a) (z a)).rootInput fun v => num (names a v)) := by
  have tokens := hashTime_ofFn (H := H) hn
    (f := fun a v => (H a (seedInput (z a) [0, h a, v.val, (num (names a v) : ZMod (size (n a) (h a) (h a + 1))).val])).2)
    (hashTime_token hn.weaken hz.weaken (by polytime) (by polytime) (by polytime [btime_num, btime_size]))
  exact hashTime_hash hn (tokens.apply (fun a tokens => rowInput (h a + 1) 0 0 tokens) (by polytime [ptime_rowInput]))

end SmallMemory.Parties
