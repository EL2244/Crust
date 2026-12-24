import RangeAvoidance.FindRoot.Arthur

/-!
# Checksums of checksums (Sections 4.1, 4.3 and 8.3)

The encoding of a word's labels does not grow with the length of a block. So we choose blocks long enough that each
layer of the encoding fills only half as many blocks as the word did. The layers form a sequence of words, each of
which can be read once the root label of the one before is known. That sequence has encodings of its own, and so on
down to single blocks.

Every sequence here has the same number `J` of words. A single word is the sequence that repeats it.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- Schemes for all heights, and blocks that are long enough for them: a block holds two positions of one layer, for
each of `J` encodings. -/
structure Layout (N : ℕ) where
  scheme : ∀ h, Scheme N h
  (J Λ B : ℕ)
  depth_lt : ∀ h ≤ N + 1, (scheme h).code.depth < J
  width_le : ∀ h ≤ N + 1, (scheme h).code.width ≤ Λ
  lt_slot : N < Λ
  slots_le : Λ * (2 * J) ≤ B

namespace Layout

variable {N : ℕ} (L : Layout N) (G : Str N → Str L.B)

theorem J_pos : 0 < L.J := Nat.zero_lt_of_lt (L.depth_lt 0 (Nat.zero_le _))

theorem room_lt : N * 2 < L.B :=
  (Nat.mul_lt_mul_of_lt_of_le L.lt_slot (by have := L.J_pos; omega) (by have := L.J_pos; omega)).trans_le L.slots_le

/-- A label for each word of a sequence. -/
abbrev Roots : Type := Fin L.J → Str N

/-- A sequence gives its word number `l` as a function of the root label of the word before. -/
abbrev Sequence : Type := ℕ → Str N → Word L.B

/-- The label of the word before the word number `l`. -/
def previous (τs : L.Roots) (l : ℕ) : Str N := if l = 0 then fun _ => 0 else orZero τs (l - 1)

/-- Record `τ` as the label of the word number `l`. -/
def store (τs : L.Roots) (l : ℕ) (τ : Str N) : L.Roots := fun j => if j.val = l then τ else τs j

/-- The first `k` words of the sequence `Y`, of height `h`, have the root labels `τs`. -/
def Compresses (h : ℕ) (Y : L.Sequence) (k : ℕ) (τs : L.Roots) : Prop :=
  ∀ l < k, IsRoot G h (Y l (L.previous τs l)) (orZero τs l)

/-- The table number `j`, with `2 ^ (h + 1)` positions, in the word of `2 ^ h` blocks that `τ` describes (Definition 9.5). -/
def segment (h j : ℕ) (τ : Str N) : (L.scheme (h + 1)).Table :=
  fun a => slot _ L.Λ (G (expand G τ (List.ofFn a).tail)) (2 * j + (a 0).val)

/-- The layer `l` of the encoding of the tree with the root label number `j`, computed from the root label `τ` of the layer
before. -/
def nextLayer (h : ℕ) (τs : L.Roots) (l : ℕ) (τ : Str N) (j : ℕ) : (L.scheme (h + 1)).Table := fun a =>
  if l = 0 then (L.scheme (h + 1)).code.start (expansion G (h + 1) (orZero τs j) a)
  else (L.scheme (h + 1)).code.rule (l - 1) a (around (L.segment G h j τ) a)

/-- **The derived sequence (Definition 8.10(b))** of a sequence of height `h + 1` with the root labels `τs`. It has height `h`,
and its word number `l` holds the layer `l` of all `J` encodings. -/
def derived (h : ℕ) (τs : L.Roots) : L.Sequence := fun l τ path =>
  sideBySide L.B L.Λ fun k => L.nextLayer G h τs l τ (k / 2) (ofList (h + 1) ((if k % 2 = 0 then 0 else 1) :: path))

/-- After a sequence of height `h` with the root labels `τs`, the whole chain of derived sequences is compressible. -/
def ChainCompresses : ℕ → L.Roots → Prop
  | 0, _ => True
  | h + 1, τs => ∃ σs, L.Compresses G h (L.derived G h τs) L.J σs ∧ ChainCompresses h σs

/-- **Definition 8.12.** The sequence is hereditarily compressible. -/
def Hereditary (h : ℕ) (Y : L.Sequence) : Prop := ∃ τs, L.Compresses G h Y L.J τs ∧ L.ChainCompresses G h τs

/-- What Decide returns for a single word: its root label if it is hereditarily compressible, and nothing otherwise. -/
def verdict (h : ℕ) (Y : Word L.B) : Option (Str N) := first fun τ => IsRoot G h Y τ ∧ L.ChainCompresses G h fun _ => τ

variable {L G} {h k l j : ℕ} {Y : L.Sequence} {τs σs : L.Roots} {τ : Str N}

theorem orZero_store (lt : k < L.J) (l : ℕ) : orZero (L.store τs k τ) l = if l = k then τ else orZero τs l := by
  by_cases eq : l = k <;> simp [orZero, store, eq, lt]

theorem Compresses.store (old : L.Compresses G h Y k τs) (lt : k < L.J) (root : IsRoot G h (Y k (L.previous τs k)) τ) :
    L.Compresses G h Y (k + 1) (L.store τs k τ) := fun l le => by
  have same : L.previous (L.store τs k τ) l = L.previous τs l := by
    unfold previous
    split
    · rfl
    · rw [orZero_store lt, ite_eq_right (by omega)]
  rw [same, orZero_store lt]
  split
  · next eq => exact eq ▸ root
  · exact old l (by omega)

theorem Compresses.mono (old : L.Compresses G h Y k τs) (le : l ≤ k) : L.Compresses G h Y l τs :=
  fun i lt => old i (lt.trans_le le)

/-- The words of a sequence, as far as they compress, are well defined. -/
theorem Compresses.previous_eq (r : L.Compresses G h Y k τs) (r' : L.Compresses G h Y k σs) :
    L.previous τs k = L.previous σs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (r k k.lt_succ_self).unique (ih (r.mono k.le_succ) (r'.mono k.le_succ) ▸ r' k k.lt_succ_self)

theorem Compresses.unique (r : L.Compresses G h Y L.J τs) (r' : L.Compresses G h Y L.J σs) : τs = σs :=
  funext fun j => by simpa [previous, orZero] using (r.mono j.2).previous_eq (r'.mono j.2)

/-- The root labels of the derived sequence describe the layers of the encodings. -/
theorem Compresses.segment_eq (r : L.Compresses G h (L.derived G h τs) L.J σs) (le : h ≤ N) (hj : j < L.J) (hl : l < L.J) :
    L.segment G h j (orZero σs l) = (L.scheme (h + 1)).code.run (expansion G (h + 1) (orZero τs j)) l := by
  have unpack (l) (hl : l < L.J) : L.segment G h j (orZero σs l) = L.nextLayer G h τs l (L.previous σs l) j := by
    funext a
    have bit := ZMod.val_lt (a 0)
    have low : (if (2 * j + (a 0).val) % 2 = 0 then 0 else 1) = a 0 := by
      rw [Nat.mul_add_mod]
      rcases F2.eq_zero_or_one (a 0) with eq | eq <;> rw [eq] <;> rfl
    rw [segment, (r l hl).block L.room_lt.le (by simp), derived,
      slot_sideBySide _ (L.width_le _ (by omega)) ((Nat.mul_le_mul_left _ (by omega)).trans L.slots_le), low,
      show (2 * j + (a 0).val) / 2 = j by omega, show a 0 :: (List.ofFn a).tail = List.ofFn a by rw [List.ofFn_succ]; rfl,
      ofList_ofFn]
  induction l with
  | zero => exact unpack 0 hl
  | succ l ih =>
    rw [unpack _ hl]
    exact congrArg (fun T a => (L.scheme (h + 1)).code.rule l a (around T a)) (ih (by omega))

/-- So if the chain compresses, Merlin has a short description of the encoding of each word's labels. -/
theorem ChainCompresses.exists_candidate (chain : L.ChainCompresses G (h + 1) τs) (le : h ≤ N) (hj : j < L.J) :
    ∃ τ, L.segment G h j τ = (L.scheme (h + 1)).encode (expansion G (h + 1) (orZero τs j)) :=
  let ⟨_, r, _⟩ := chain
  ⟨_, r.segment_eq le hj (L.depth_lt _ (Nat.succ_le_succ le))⟩

theorem verdict_eq_some {Y : Word L.B} :
    L.verdict G h Y = some τ ↔ IsRoot G h Y τ ∧ L.ChainCompresses G h fun _ => τ :=
  first_eq_some.trans ⟨And.left, fun good => ⟨good, fun _ other _ => (congrArg lex (good.1.unique other.1)).le⟩⟩

theorem not_hereditary_of_verdict {Y : Word L.B} (none : L.verdict G h Y = none) : ¬L.Hereditary G h fun _ _ => Y := by
  rintro ⟨τs, r, chain⟩
  have same : (fun _ => orZero τs 0) = τs := funext fun j => ((r 0 L.J_pos).unique (r j j.2)).trans (dite_eq_left j.2)
  exact first_eq_none.1 none _ ⟨r 0 L.J_pos, same.symm ▸ chain⟩

end Layout

end RangeAvoidance
