import Standards.Fips197.Lemmas

/-! AES of the library on numbered bytes: byte `r + 4 c` of a state is `s[r, c]`, and byte `4 j + r` of a key schedule
is byte `r` of word `j`. -/
namespace Agree.Aes
open Standards Standards.Fips197

/-- Byte `i` after `SUBBYTES` and `SHIFTROWS`. -/
def subShift (s : Nat → Byte) (i : Nat) : Byte := SBOX (s ((i + 4 * (i % 4)) % 16))

/-- Byte `i` after `MIXCOLUMNS`. -/
def mix (s : Nat → Byte) (i : Nat) : Byte :=
  let x (t : Nat) := s (i / 4 * 4 + (i + t) % 4)
  0x02 • x 0 ^^^ 0x03 • x 1 ^^^ x 2 ^^^ x 3

def state (s : Nat → Byte) : State := array fun r c => s (r + 4 * c)

theorem state_congr {s t : Nat → Byte} (h : ∀ i < 16, s i = t i) : state s = state t :=
  State.ext fun r c => by simp only [state, Fin.getElem_fin, get_array]; exact h _ (by omega)

theorem subShift_eq (s : Nat → Byte) : SHIFTROWS (SUBBYTES (state s)) = state (subShift s) :=
  State.ext fun r c => by
    simp only [SHIFTROWS, SUBBYTES, state, subShift, Fin.getElem_fin, get_array, val_mod]
    congr 2; omega

theorem mix_eq (s : Nat → Byte) : MIXCOLUMNS (state s) = state (mix s) :=
  State.ext fun r c => by
    have h := get_MIXCOLUMNS (state s) c
    have e (a b : Nat) (hb : b < 4) : (b + 4 * c.val) / 4 * 4 + (b + 4 * c.val + a) % 4 = (b + a) % 4 + 4 * c.val := by omega
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
      simp only [Fin.getElem_fin] at h ⊢
      simp only [h]
      simp only [state, get_array, mix]
      rw [e _ _ (by omega), e _ _ (by omega), e _ _ (by omega), e _ _ (by omega)]
      try ac_rfl

variable {Nk Nr : Nat}

/-- `W` numbers the bytes of the schedule `w`. -/
def Numbers (W : Nat → Byte) (w : Schedule Nr) : Prop :=
  ∀ j (hj : j < 4 * (Nr + 1)) r (hr : r < 4), W (4 * j + r) = w[j][r]

theorem add_eq {W : Nat → Byte} {w : Schedule Nr} (hW : Numbers W w) (s : Nat → Byte) (n : Nat) (h) :
    ADDROUNDKEY (state s) (four w (4 * n) h) = state fun i => s i ^^^ W (16 * n + i) :=
  State.ext fun r c => by
    have := hW (4 * n + c) (by omega) r r.isLt
    simp [ADDROUNDKEY, state, ← this, show 4 * (4 * n + c.val) + r = 16 * n + (r + 4 * c) by omega]

/-- The cipher, from states `S r` that follow the rounds. -/
theorem getElem_CIPHER (x : Block) {w : Schedule Nr} {W : Nat → Byte} (hW : Numbers W w) (S : Nat → Nat → Byte)
    (first : ∀ i (h : i < 16), S 0 i = x[i] ^^^ W i)
    (next : ∀ r, r + 1 < Nr → ∀ i < 16, S (r + 1) i = mix (subShift (S r)) i ^^^ W (16 * (r + 1) + i))
    (i : Nat) (hi : i < 16) : (CIPHER x Nr w)[i] = subShift (S (Nr - 1)) i ^^^ W (16 * Nr + i) := by
  have x' : toState x = state fun i => if h : i < 16 then x[i] else 0 :=
    State.ext fun r c => by simp [toState, state, show r.val + 4 * c.val < 16 by omega]
  suffices e : CIPHER x Nr w = toBlock (state fun i => subShift (S (Nr - 1)) i ^^^ W (16 * Nr + i)) by
    simp [e, toBlock, state, Nat.mod_add_div]
  simp only [CIPHER, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [foldl_between (fun n s => s = state (S (n - 1))) _ (by omega) ?_ fun n h s e => ?_]
  · rw [Nat.add_sub_cancel, subShift_eq, add_eq hW]
  · rw [x', add_eq hW _ 0]; exact state_congr fun i h => by simp [first i h, h]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [e, subShift_eq, mix_eq, add_eq hW, Nat.add_sub_cancel]
    exact state_congr fun i hi => (next n (by omega) i hi).symm

/-- Byte `r` of `temp` in step 14 of Algorithm 2, from the bytes `a` of the word before. -/
def added (Nk j : Nat) (a : Nat → Byte) (r : Nat) : Byte :=
  if j % Nk = 0 then SBOX (a ((r + 1) % 4)) ^^^ if r = 0 then pow 0x02 (j / Nk - 1) else 0
  else if Nk > 6 ∧ j % Nk = 4 then SBOX (a r) else a r

theorem getElem_temp [Combination Nk Nr] (j h) (a : Word) (A : Nat → Byte) (hA : ∀ t (ht : t < 4), A t = a[t])
    (r : Nat) (hr : r < 4) : (temp Nk j h a)[r] = added Nk j A r := by
  have := table3 Nk
  have m : (((j : Int) mod Nk).val : Nat) = j % Nk := by rw [val_mod]; omega
  have e : temp Nk j h a = if j % Nk = 0 then SUBWORD (ROTWORD a) ^^^ #v[pow 0x02 (j / Nk - 1), 0, 0, 0]
      else if Nk > 6 ∧ j % Nk = 4 then SUBWORD a else a := by simp only [temp, m, (Rcon_eq ..).1]
  rw [e, added, hA _ (Nat.mod_lt _ (by decide)), hA r hr]
  generalize pow 0x02 (j / Nk - 1) = c
  repeat' split
  all_goals match r with
    | 0 | 1 | 2 | 3 => first | omega | simp [SUBWORD, ROTWORD]

/-- The key expansion, from bytes that follow its recurrence. -/
theorem numbers_KEYEXPANSION [Combination Nk Nr] (key : Vector Byte (4 * Nk)) (W : Nat → Byte)
    (first : ∀ i (h : i < 4 * Nk), W i = key[i])
    (next : ∀ j, Nk ≤ j → j < 4 * (Nr + 1) → ∀ r < 4,
      W (4 * j + r) = W (4 * (j - Nk) + r) ^^^ added Nk j (fun t => W (4 * (j - 1) + t)) r) :
    Numbers W (KEYEXPANSION Nk key) := by
  have := table3 Nk
  intro j
  induction j using Nat.strongRecOn with | ind j ih => ?_
  intro hj r hr
  rw [get_KEYEXPANSION]
  split
  · rw [get_four, first]
  · rw [next j (by omega) hj r hr, get_xor, ih _ (by omega) (by omega) r hr,
      getElem_temp _ _ _ _ (ih (j - 1) (by omega) (by omega))]

end Agree.Aes
