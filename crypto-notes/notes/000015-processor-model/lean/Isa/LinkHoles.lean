import Isa.LinkSound
/-!
# Code before linking

An object is code with holes of four bytes, which a linker fills so that they name the places that it gives to the data.
-/
namespace Isa.Link
open Core

structure Object where
  a64 : Bool
  pieces : List (List Byte × List Nat)      -- the code in pieces; for each hole, the number of bytes between it and the hole before (or the start of the piece)
  labels : List Nat
  data : List Data

def fill (f : Nat → BitVec 32) : Nat → List Nat → List Byte → List Byte
  | _, [], bs => bs
  | k, g :: r, bs => bs.take g ++ (f k).extractLsb' 0 8 :: (f k).extractLsb' 8 8 :: (f k).extractLsb' 16 8 :: (f k).extractLsb' 24 8 :: fill f (k + 1) r (bs.drop (g + 4))

/-- What a linker chooses: the distance of each block of data, and the contents of each hole of each piece. -/
abbrev Choice := (Nat → W) × (Nat → Nat → BitVec 32)

/-- The code from piece j on. -/
def Object.from (O : Object) (c : Choice) (j : Nat) : List Byte := (O.pieces.zipIdx.drop j).flatMap fun z => fill (c.2 z.2) 0 z.1.2 z.1.1

def Object.link (O : Object) (c : Choice) : Image := ⟨O.a64, O.from c 0, O.labels, O.data.zipIdx.map fun z => (c.1 z.2, z.1)⟩

/-- The holes name what the text names. -/
def Resolved (p : Program) (I : Image) (o : Observer) (base : W) : Prop := ∀ k x l, p.code[k]? = some x →
  row I o x (I.labels.getD k 0) (I.labels.getD (k + 1) 0) (I.bytes.drop (I.labels.getD k 0)) = some l → ∀ z ∈ l, z.Holds I base

/-- An image that passes the check without holes is resolved. -/
theorem Resolved.of_ok {p : Program} {I : Image} {o base} (hb : I.a64 = true → base.toNat % 4096 = 0) (h : partOk p I o 0 p.code.length = true) : Resolved p I o base := by
  simp only [partOk, Option.any_eq_true, List.all_eq_true] at h
  obtain ⟨l, h, g⟩ := h
  intro k x l' hx r z hz
  obtain ⟨_, s, r'⟩ := part_row h (Nat.zero_le k) (by simpa using (List.getElem?_eq_some_iff.1 hx).1) hx
  cases r.symm.trans r'
  exact Owed.holds hb (g z (s hz))

/-- A choice that fails P if any does.  The kernel computes with numbers in closed terms only, so a check is run on an opaque constant of this type. -/
def Worst (P : Choice → Prop) := {c : Choice // (∃ x, ¬ P x) → ¬ P c}
instance {P : Choice → Prop} : Nonempty (Worst P) := ⟨⟨Classical.epsilon fun x => ¬ P x, Classical.epsilon_spec⟩⟩
theorem Worst.all {P : Choice → Prop} (w : Worst P) (h : P w.1) (c : Choice) : P c := Classical.byContradiction fun n => w.2 ⟨c, n⟩ h

/-- The check of piece j of n, which holds m instructions.  Each piece but the first begins with an instruction. -/
def piece (p : Program) (O : Object) (o : Observer) (m n : Nat) (c : Choice) (j : Nat) : Option (List Owed) :=
  let skip := if j = 0 then O.labels.getD 0 0 else 0
  if j + 1 == n || O.pieces[j]?.any fun z => skip ≤ (fill (c.2 j) 0 z.2 z.1).length &&
      O.labels.getD (m * j) 0 + ((fill (c.2 j) 0 z.2 z.1).length - skip) == O.labels.getD (m * (j + 1)) 0 then
    rows (O.link c) o ((p.code.drop (m * j)).take m) (O.labels.drop (m * j)) ((O.from c j).drop skip)
  else none

def Passes (p : Program) (O : Object) (o : Observer) (m n : Nat) (c : Choice) : Prop := ∀ j < n, (piece p O o m n c j).isSome = true

/-- The same for one choice, with what is owed. -/
def pieceOk (p : Program) (O : Object) (o : Observer) (m n : Nat) (c : Choice) (j : Nat) : Bool := (piece p O o m n c j).any (·.all (·.ok (O.link c)))

theorem Passes.part {p O o m n c} (h : Passes p O o m n c) (j) (lt : j < n) : part p (O.link c) o (m * j) m = piece p O o m n c j := by
  have q (j) (lt : j < n) := Option.isSome_iff_exists.1 (h j lt)
  have e : (O.link c).bytes.drop (O.labels.getD (m * j) 0) = (O.from c j).drop (if j = 0 then O.labels.getD 0 0 else 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨_, a⟩ := q j (by omega)
      have := (Option.ite_none_right_eq_some.1 a).1
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨z, hz, le, l⟩ := this.resolve_left (by omega)
      have lt' := (List.getElem?_eq_some_iff.1 hz).1
      rw [← l, ← List.drop_drop, ih (by omega), List.drop_drop, Nat.add_sub_cancel' le, Object.from,
        List.drop_eq_getElem_cons (l := O.pieces.zipIdx) (by simpa using lt'), List.flatMap_cons]
      simp only [List.getElem_zipIdx, Nat.zero_add, (List.getElem?_eq_some_iff.1 hz).2, List.drop_left]; rfl
  obtain ⟨_, a⟩ := q j lt
  exact (congrArg _ e).trans (if_pos (Option.ite_none_right_eq_some.1 a).1).symm

theorem Object.data_link (O : Object) (c : Choice) : (O.link c).data.map (·.2) = O.data := by
  simp only [link, List.map_map]; exact List.zipIdx_map_fst ..

theorem Passes.linked {p : Program} {O : Object} {o m n base c} (h : Passes p O o m n c) (len : p.code.length ≤ m * n)
    (hl : (O.link c).bytes.length ≤ 2 ^ 64) (hb : O.a64 = true → base.toNat % 4 = 0) (r : Resolved p (O.link c) o base) : Linked p (O.link c) o base := fun k x hx => by
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have := Nat.div_add_mod k m; have := Nat.mod_lt k m0
  have jn : k / m < n := Nat.div_lt_of_lt_mul (by omega)
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 (h _ jn)
  obtain ⟨l', _, q⟩ := part_row ((h.part _ jn).trans e) (k := k) (by omega) (by omega) hx
  exact row_ok hl hb q (r k x l' hx q)

theorem Linked.ofHoles {p : Program} {O : Object} {o m n base} (w : Worst (Passes p O o m n)) (h : Passes p O o m n w.1) (len : p.code.length ≤ m * n) (c : Choice)
    (hl : (O.link c).bytes.length ≤ 2 ^ 64) (hb : O.a64 = true → base.toNat % 4 = 0) (r : Resolved p (O.link c) o base) : Linked p (O.link c) o base :=
  (w.all h c).linked len hl hb r

/-- A choice with which all pieces pass is resolved. -/
theorem Resolved.ofPieces {p : Program} {O : Object} {o m n base c} (h : ∀ j < n, pieceOk p O o m n c j = true) (len : p.code.length ≤ m * n)
    (hb : O.a64 = true → base.toNat % 4096 = 0) : Passes p O o m n c ∧ Resolved p (O.link c) o base := by
  simp only [pieceOk, Option.any_eq_true, List.all_eq_true] at h
  have P : Passes p O o m n c := fun j lt => by obtain ⟨l, e, _⟩ := h j lt; simp [e]
  refine ⟨P, fun k x l' hx r z hz => ?_⟩
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have := Nat.div_add_mod k m; have := Nat.mod_lt k m0
  have jn : k / m < n := Nat.div_lt_of_lt_mul (by omega)
  obtain ⟨l, e, g⟩ := h _ jn
  obtain ⟨_, s, r'⟩ := part_row ((P.part _ jn).trans e) (k := k) (by omega) (by omega) hx
  cases r.symm.trans r'
  exact Owed.holds hb (g z (s hz))

/-- Bytes written as numbers of 16 bytes each, low byte first, and a rest. -/
def unpack (cs : List Nat) (rest : List Byte) : List Byte :=
  let b := fun c k => BitVec.ofNat 8 (Nat.shiftRight c k)
  cs.foldr (fun c r => b c 0 :: b c 8 :: b c 16 :: b c 24 :: b c 32 :: b c 40 :: b c 48 :: b c 56 :: b c 64 :: b c 72 :: b c 80 :: b c 88 :: b c 96 :: b c 104 :: b c 112 :: b c 120 :: r) rest

end Isa.Link
