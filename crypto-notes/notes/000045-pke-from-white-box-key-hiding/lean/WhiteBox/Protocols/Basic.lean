import WhiteBox.Cipher.Basic

/-!
# Bob withholds one entry (Protocol 5.2)

Alice encrypts a secret input by hand, announcing each address, and Bob announces the entry. At the target table he stays
silent, and publishes the rest of the key instead. Alice gets to the withheld entry from the other side, by running the
program and working backward.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography

/-- A target is a bit of the entries of one table, or a bit of the whitening key. -/
abbrev Target (p : Params) : Type := Fin p.L × Fin p.b ⊕ Fin p.n'

variable {p : Params}

instance : Inhabited (Target p) := ⟨.inl (⟨0, p.positive.1⟩, ⟨0, p.positive.2.2⟩)⟩

/-- The number of the target's table. The whitening key counts as one more table. -/
def Target.table (i : Target p) : ℕ := i.elim (fun x => x.1.val) fun _ => p.L

/-- The first `ℓ` strings of a list, followed by zeros. -/
def first {L m : ℕ} (ℓ : ℕ) (c : Fin L → Str m) : Fin L → Str m := fun i j => if i.val < ℓ then c i j else 0

/-- The part of the key that comes after table `ℓ`, with zeros in the other places. -/
def keyAfter (ℓ : ℕ) (k : Key p) : Key p :=
  (fun i c j => if ℓ < i.val then k.1 i c j else 0, fun j => if ℓ < p.L then k.2 j else 0)

/-- What follows Bob's first message: Alice's addresses, Bob's entries, and the part of the key that he publishes. -/
abbrev Conversation (p : Params) : Type := Addresses p × Entries p × Key p

/-- The conversation for the key `k` and the target `i`, when Alice takes her addresses from `c`. -/
def conversation (k : Key p) (i : Target p) (c : Addresses p) : Conversation p :=
  (first (i.table + 1) c, first i.table (entries k.1 c), keyAfter i.table k)

/-- Bob's output. -/
def bobBit (k : Key p) (i : Target p) (c : Addresses p) : F2 := i.elim (fun x => k.1 x.1 (c x.1) x.2) fun j => k.2 j

/-- The inputs of the round permutations, found from the last state `x` with the inverse permutations `Q`. -/
def backward (Q : Rounds p) (T : Tables p) (x : Block p) : Fin (p.L + 1) → Block p :=
  Fin.reverseInduction (Q (Fin.last p.L) x) fun ℓ y => Q ℓ.castSucc (unlookup T ℓ y)

/-- Alice's output. She has her input `v`, the program's output `w`, the announced entries `s` and the published part of
the key. -/
def aliceBit (P Q : Rounds p) (v w : Block p) (s : Entries p) (later : Key p) : Target p → F2
  | .inl (ℓ, j) =>
    (p.op ℓ).solve (word (state P (constTables s) v ℓ.castSucc)) (word (backward Q later.1 (whiten later.2 w) ℓ.succ)) j
  | .inr j => w (j.castLE p.fits.2) - state P (constTables s) v (Fin.last p.L) (j.castLE p.fits.2)

theorem Target.table_le (i : Target p) : i.table ≤ p.L := by
  rcases i with ⟨ℓ, _⟩ | _
  exacts [ℓ.2.le, le_rfl]

section
variable {L m ℓ : ℕ} {c c' : Fin L → Str m}

theorem first_of_lt {i : Fin L} (h : i.val < ℓ) : first ℓ c i = c i := funext fun _ => ite_eq_left h

theorem first_eq_iff : first ℓ c = first ℓ c' ↔ ∀ i : Fin L, i.val < ℓ → c i = c' i := by
  refine ⟨fun same i h => by rw [← first_of_lt (c := c) h, same, first_of_lt h], fun same => funext₂ fun i j => ?_⟩
  unfold first
  split_ifs with h
  exacts [congrFun (same i h) j, rfl]

@[simp] theorem first_first (ℓ ℓ' : ℕ) : first ℓ (first ℓ' c) = first (min ℓ ℓ') c :=
  funext₂ fun i j => by simp only [first, lt_min_iff, ite_and]

theorem first_of_le (h : L ≤ ℓ) : first ℓ c = c := funext fun i => first_of_lt (i.2.trans_le h)

end

/-- The addresses that Alice sends up to table `n`, if her input is `v` and Bob announces the entries `s`. -/
def sent (P : Rounds p) (n : ℕ) (s : Entries p) (v : Block p) : Addresses p :=
  first (n + 1) (accessPattern P (constTables s) v)

/-- An input is consistent with a conversation exactly if it has the same addresses under the key. -/
theorem sent_eq_iff (P : Rounds p) (T : Tables p) (n : ℕ) (c : Addresses p) (v : Block p) :
    sent P n (first n (entries T c)) v = first (n + 1) c ↔ first (n + 1) (accessPattern P T v) = first (n + 1) c := by
  simp only [sent, first_eq_iff]
  refine ⟨fun same ℓ before => ?_, fun same ℓ before => ?_⟩ <;>
    refine Eq.trans (accessPattern_congr fun i earlier => ?_) (same ℓ before) <;>
    rw [same i (by omega), constTables, first_of_lt (by omega), entries]

variable {P Q : Rounds p} {T : Tables p} {v : Block p}

/-- With the announced entries Alice follows the encryption as far as the target. -/
theorem state_announced {n : ℕ} {ℓ : Fin (p.L + 1)} (le : ℓ.val ≤ n) :
    state P (constTables (first n (entries T (accessPattern P T v)))) v ℓ = state P T v ℓ :=
  state_congr fun _ hi => first_of_lt (hi.trans_le le)

/-- With the later tables she retraces it from the end. -/
theorem backward_eq (inverts : ∀ ℓ, Q ℓ (state P T v ℓ) = roundInput P T v ℓ) {T' : Tables p} {ℓ : Fin (p.L + 1)}
    (same : ∀ i : Fin p.L, ℓ.val ≤ i.val → T' i = T i) :
    backward Q T' (state P T v (Fin.last p.L)) ℓ = roundInput P T v ℓ := by
  induction ℓ using Fin.reverseInduction with
  | last => rw [backward, Fin.reverseInduction_last, inverts]
  | cast ℓ ih =>
    rw [backward, Fin.reverseInduction_castSucc, ← backward, ih fun i hi => same i (Nat.le_of_succ_le hi), unlookup,
      same ℓ le_rfl, ← unlookup, roundInput, Fin.cases_succ, unlookup_lookup, inverts]

/-- **The parties agree** whenever the program is right on Alice's input. -/
theorem aliceBit_eq_bobBit {k : Key p} (inverts : ∀ ℓ, Q ℓ (state P k.1 v ℓ) = roundInput P k.1 v ℓ) (i : Target p) :
    aliceBit P Q v (encrypt P k v) (first i.table (entries k.1 (accessPattern P k.1 v))) (keyAfter i.table k) i =
      bobBit k i (accessPattern P k.1 v) := by
  rcases i with ⟨ℓ, j⟩ | j
  · have whitening : (keyAfter ℓ k).2 = k.2 := funext fun _ => ite_eq_left ℓ.2
    have later (i : Fin p.L) (hi : ℓ.succ.val ≤ i.val) : (keyAfter ℓ k).1 i = k.1 i := funext₂ fun _ _ => ite_eq_left hi
    simp only [aliceBit, Target.table, Sum.elim_inl]
    rw [state_announced (n := ℓ) (ℓ := ℓ.castSucc) le_rfl, whitening, encrypt, whiten_whiten, backward_eq inverts later,
      roundInput, Fin.cases_succ, solve_lookup]
    rfl
  · simp only [aliceBit, Target.table, Sum.elim_inr]
    rw [state_announced (n := p.L) (ℓ := Fin.last p.L) le_rfl]
    simp [encrypt, whiten, bobBit]

end WhiteBox
