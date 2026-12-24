import QuantumIdealCipher.Oracles.Held

/-! # The two constructions as one

These are the vertices and coordinates of Definitions 10.2 and 10.5, and their analogues in Appendix A.

One encryption passes through words `x 0, …, x (r + d - 1)`, its coordinates. The state after `i` rounds, the vertex of
level `i`, is `x i, …, x (i + d - 1)`. Round `i`, counted from 0, leads from level `i` to level `i + 1`, and the cipher
joins level 0 to level `r`. A Feistel network has `d = 2`. The Even–Mansour cipher has `d = 1`, and one more word, its
key, at every vertex. -/

noncomputable section
namespace QuantumIdealCipher

/-- The parameters of a Feistel network or an Even–Mansour cipher with enough rounds. -/
structure Network : Type 1 where
  /-- The number of words in a block. -/
  d : ℕ
  /-- The number of rounds. -/
  r : ℕ
  /-- The part of the key that is control data. -/
  Key : Type
  [fintype : Fintype Key] [decidableEq : DecidableEq Key] [inhabited : Inhabited Key]
  d_eq : d = 1 ∨ d = 2
  /-- Thirteen Feistel rounds, or nine Even–Mansour rounds. -/
  enough : 4 * d + 5 ≤ r

attribute [instance] Network.fintype Network.decidableEq Network.inhabited

namespace Network
variable (net : Network) {V : Type}

/-- All that arithmetic needs to know. -/
theorem bounds : 1 ≤ net.d ∧ net.d ≤ 2 ∧ 4 * net.d + 5 ≤ net.r := by
  have := net.d_eq
  have := net.enough
  omega

instance : NeZero net.r := ⟨by have := net.bounds; omega⟩

/-- The round functions: one for each round and each key. For Even–Mansour they are permutations. -/
@[reducible] def roundShape : Shape :=
  { Tag := Fin net.r × net.Key, keyWords := 0, width := 1, invertible := decide (net.d = 1) }

/-- The cipher. The key of Even–Mansour is a word of the query, and the key of a Feistel network is its tag. -/
@[reducible] def cipherShape : Shape := { Tag := net.Key, keyWords := 2 - net.d, width := net.d, invertible := true }

/-- A round entry. -/
abbrev Round (V : Type) : Type := Entry net.roundShape V

/-- A cipher entry. -/
abbrev Cipher (V : Type) : Type := Entry net.cipherShape V

/-- The level from which round `i` is queried, forwards or backwards. -/
def near (back : Bool) (i : ℕ) : ℕ := if back then i + 1 else i

/-- The coordinate that the answer of round `i` determines. -/
def far (back : Bool) (i : ℕ) : ℕ := if back then i else i + net.d

/-- The level from which the cipher is queried, forwards or backwards. -/
def outer (back : Bool) : ℕ := if back then net.r else 0

end Network

open Network (near)
variable {net : Network} {V V' : Type} [AddCommGroup V]

/-- The input (`false`) or the output (`true`) of a round entry. -/
@[simp] abbrev Entry.sideWord (w : net.Round V) (b : Bool) : V := w.word (.inr (b, 0))

/-- A key and values for the coordinates. `mask` is the key of the Even–Mansour cipher, and a Feistel network ignores
it. -/
@[ext] structure Trace (net : Network) (V : Type) where
  key : net.Key
  mask : V
  x : ℕ → V

namespace Trace

/-- Applies a function to every word. -/
@[simps] def map (f : V → V') (t : Trace net V) : Trace net V' := ⟨t.key, f t.mask, fun c => f (t.x c)⟩

/-- The input (`false`) and the output (`true`) of round `i`, in terms of the coordinates. -/
def side (t : Trace net V) (i : ℕ) : Bool → V
  | false => if net.d = 2 then t.x (i + 1) else t.x i + t.mask
  | true => if net.d = 2 then t.x i + t.x (i + 2) else t.x (i + 1)

/-- The entry that round `i` would need in order to produce these coordinates. -/
def round (t : Trace net V) (i : Fin net.r) : net.Round V := ⟨(i, t.key), Sum.elim Fin.elim0 fun p => t.side i p.1⟩

/-- The entry that the cipher would need in order to agree. -/
def cipher (t : Trace net V) : net.Cipher V := ⟨t.key, Sum.elim (fun _ => t.mask) fun p => t.x (net.outer p.1 + p.2)⟩

/-- What has to be added to the answer of round `i` to get the coordinate that it determines. -/
def offset (t : Trace net V) (i : ℕ) : Bool → V
  | false => if net.d = 2 then t.x i else 0
  | true => if net.d = 2 then t.x (i + 2) else t.mask

/-- The trace with `v` at one coordinate, and zero elsewhere. -/
@[simps] def single (key : net.Key) (c : ℕ) (v : V) : Trace net V := ⟨key, 0, fun c' => if c' = c then v else 0⟩

/-- The coordinates that two entries of consecutive rounds determine. The others are zero. -/
def ofPair (w w' : net.Round V) : Trace net V where
  key := w.tag.2
  mask := if net.d = 2 then 0 else w.sideWord true + w'.sideWord false
  x c :=
    if net.d = 2 then
      if c = w.tag.1 then w.sideWord true + w'.sideWord false
      else if c = w.tag.1 + 1 then w.sideWord false
      else if c = w.tag.1 + 2 then w'.sideWord false
      else if c = w.tag.1 + 3 then w'.sideWord true + w.sideWord false
      else 0
    else
      if c = w.tag.1 then w.sideWord false + (w.sideWord true + w'.sideWord false)
      else if c = w.tag.1 + 1 then w.sideWord true
      else if c = w.tag.1 + 2 then w'.sideWord true
      else 0

/-- The coordinates that a cipher entry determines. The others are zero. -/
def ofCipher (e : net.Cipher V) : Trace net V where
  key := e.tag
  mask := if h : 0 < 2 - net.d then e.word (.inl ⟨0, h⟩) else 0
  x c :=
    if h : c < net.d then e.word (.inr (false, ⟨c, h⟩))
    else if h : net.r ≤ c ∧ c - net.r < net.d then e.word (.inr (true, ⟨c - net.r, h.2⟩)) else 0

/-- The two traces have the same vertex of level `i`. -/
structure AgreeAt (t t' : Trace net V) (i : ℕ) : Prop where
  key : t.key = t'.key
  mask : net.d = 1 → t.mask = t'.mask
  x : ∀ c, i ≤ c → c < i + net.d → t.x c = t'.x c

variable {t t' t'' : Trace net V} {i j : Fin net.r} {back : Bool}

omit [AddCommGroup V] in
theorem AgreeAt.refl (t : Trace net V) (i : ℕ) : t.AgreeAt t i := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩

omit [AddCommGroup V] in
theorem AgreeAt.symm {i : ℕ} (h : t.AgreeAt t' i) : t'.AgreeAt t i :=
  ⟨h.key.symm, fun d => (h.mask d).symm, fun c a b => (h.x c a b).symm⟩

omit [AddCommGroup V] in
theorem AgreeAt.trans {i : ℕ} (h : t.AgreeAt t' i) (h' : t'.AgreeAt t'' i) : t.AgreeAt t'' i :=
  ⟨h.key.trans h'.key, fun d => (h.mask d).trans (h'.mask d), fun c a b => (h.x c a b).trans (h'.x c a b)⟩

omit [AddCommGroup V] in
/-- A vertex is a key and two words. -/
theorem agreeAt_iff {i : ℕ} : t.AgreeAt t' i ↔
    t.key = t'.key ∧ t.x i = t'.x i ∧ if net.d = 2 then t.x (i + 1) = t'.x (i + 1) else t.mask = t'.mask := by
  have := net.bounds
  refine ⟨fun h => ⟨h.key, h.x i le_rfl (by omega), ?_⟩,
    fun ⟨key, first, second⟩ => ⟨key, fun d => ?_, fun c _ _ => ?_⟩⟩
  · split_ifs
    exacts [h.x _ (by omega) (by omega), h.mask (by omega)]
  · rwa [ite_eq_right (by omega)] at second
  · obtain rfl | ⟨rfl, d⟩ : c = i ∨ c = i + 1 ∧ net.d = 2 := by omega
    exacts [first, by rwa [ite_eq_left d] at second]

@[simp] theorem round_tag (t : Trace net V) (i : Fin net.r) : (t.round i).tag = (i, t.key) := rfl

@[simp] theorem round_word (t : Trace net V) (i : Fin net.r) (p : Bool × Fin 1) :
    (t.round i).word (no_index (.inr p)) = t.side i p.1 := rfl

omit [AddCommGroup V] in
@[simp] theorem cipher_tag (t : Trace net V) : t.cipher.tag = t.key := rfl

omit [AddCommGroup V] in
@[simp] theorem cipher_answer (t : Trace net V) (back : Bool) (l : Fin net.d) :
    t.cipher.answer back l = t.x (net.outer (!back) + l) := by cases back <;> rfl

end Trace

omit [AddCommGroup V] in
theorem round_ext_iff {w w' : net.Round V} :
    w = w' ↔ w.tag = w'.tag ∧ w.sideWord false = w'.sideWord false ∧ w.sideWord true = w'.sideWord true := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨tag, input, output⟩ => Entry.ext tag (funext ?_)⟩
  rintro (l | ⟨b, l⟩)
  · exact l.elim0
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    cases b <;> assumption

/-- A round entry has two words. -/
theorem round_part (p : net.roundShape.Part) : ∃ b, p = .inr (b, 0) := by
  rcases p with l | ⟨b, l⟩
  exacts [l.elim0, ⟨b, by rw [Subsingleton.elim l 0]⟩]

namespace Trace
variable {t t' : Trace net V} {i j : Fin net.r} {back : Bool}

/-! ## What a vertex determines -/

/-- A vertex determines the query to the round after it, and to the round before it. -/
theorem round_point_congr (h : t.AgreeAt t' (near back i)) : (t.round i).point back = (t'.round i).point back := by
  refine Point.ext rfl (congrArg (Prod.mk i) h.key) (funext ?_)
  rintro (l | l)
  · exact l.elim0
  · rw [agreeAt_iff] at h
    rcases net.d_eq with d | d <;> cases back <;> simp_all [Entry.point, Shape.asked, side, near]

theorem offset_congr {i : ℕ} (h : t.AgreeAt t' (near back i)) : t.offset i back = t'.offset i back := by
  rw [agreeAt_iff] at h
  rcases net.d_eq with d | d <;> cases back <;> simp_all [offset, near]

/-- Two consecutive vertices determine the entry between them. -/
theorem round_congr (h : t.AgreeAt t' i) (h' : t.AgreeAt t' (i + 1)) : t.round i = t'.round i := by
  rw [agreeAt_iff] at h h'
  rcases net.d_eq with d | d <;> simp_all [round_ext_iff, side]

/-- A round entry leads from either of its vertices to the other. -/
theorem agreeAt_succ_iff (h : t.round i = t'.round i) : t.AgreeAt t' (i + 1) ↔ t.AgreeAt t' i := by
  obtain ⟨-, input, output⟩ := round_ext_iff.1 h
  clear h
  rcases net.d_eq with d | d <;> simp only [agreeAt_iff] <;> constructor <;> rintro ⟨_, _, _⟩ <;> simp_all [side]

omit [AddCommGroup V] in
/-- A query to the cipher is a vertex at one end. -/
theorem cipher_point_eq_iff : t.cipher.point back = t'.cipher.point back ↔ t.AgreeAt t' (net.outer back) := by
  have word : ∀ (t : Trace net V) l, (t.cipher.point back).word (.inr l) = t.x (net.outer back + l) := fun _ _ => by
    cases back <;> rfl
  refine ⟨fun h => ⟨congrArg Point.tag h, fun d => ?_, fun c _ _ => ?_⟩, fun h => Point.ext rfl h.key (funext ?_)⟩
  · exact congrFun (congrArg Point.word h) (.inl ⟨0, show 0 < 2 - net.d by omega⟩)
  · have := congrFun (congrArg Point.word h) (.inr ⟨c - net.outer back, show _ < net.d by omega⟩)
    rwa [word, word, show net.outer back + (c - net.outer back) = c by omega] at this
  · rintro (l | l)
    · exact h.mask (by have : l.val < 2 - net.d := l.2; have := net.bounds; omega)
    · rw [word, word]
      exact h.x _ (Nat.le_add_right _ _) (Nat.add_lt_add_left l.2 _)

omit [AddCommGroup V] in
/-- A cipher entry is the vertices at the two ends. -/
theorem cipher_eq_iff : t.cipher = t'.cipher ↔ t.AgreeAt t' 0 ∧ t.AgreeAt t' net.r := by
  refine ⟨fun h => ?_, fun ⟨first, last⟩ => ?_⟩
  · have ends (back) : t.AgreeAt t' (net.outer back) := cipher_point_eq_iff.1 (by rw [h])
    exact ⟨ends false, ends true⟩
  · rw [← t.cipher.point_entry false, ← t'.cipher.point_entry false, (cipher_point_eq_iff (back := false)).2 first]
    exact congrArg _ (funext fun l => last.x _ (Nat.le_add_right _ _) (Nat.add_lt_add_left l.2 _))

@[simp] theorem cipher_ofCipher (e : net.Cipher V) : (ofCipher e).cipher = e := by
  have := net.bounds
  refine Entry.ext rfl (funext ?_)
  rintro (⟨l, hl⟩ | ⟨_ | _, l, hl⟩)
  · obtain rfl : l = 0 := by have : l < 2 - net.d := hl; omega
    exact dite_eq_left hl
  · simp [cipher, ofCipher, Network.outer, show l < net.d from hl]
  · simp [cipher, ofCipher, Network.outer, show l < net.d from hl, show ¬ net.r + l < net.d by omega]

variable [Module F2 V]

theorem round_answer (t : Trace net V) (i : Fin net.r) (back : Bool) (l : Fin 1) :
    (t.round i).answer back l = t.x (net.far back i) + t.offset i back := by
  rcases net.d_eq with d | d <;> cases back <;>
    simp [Entry.answer, Shape.answered, side, offset, Network.far, d, add_comm]

/-! ## What two consecutive entries determine -/

theorem round_ofPair_left {w w' : net.Round V} (h : w.tag.1 = i) : (ofPair w w').round i = w := by
  subst h
  rcases net.d_eq with d | d <;> simp [round_ext_iff, side, ofPair, d, add_add_cancel_right]

theorem round_ofPair_right {w w' : net.Round V} (next : j.val = w.tag.1 + 1) (h : w'.tag = (j, w.tag.2)) :
    (ofPair w w').round j = w' := by
  rcases net.d_eq with d | d <;>
    simp [round_ext_iff, side, ofPair, d, h, next, Nat.add_assoc, add_add_cancel_left, add_comm (w'.sideWord true)]

theorem agreeAt_ofPair (t : Trace net V) (next : j.val = i + 1) : (ofPair (t.round i) (t.round j)).AgreeAt t j := by
  rcases net.d_eq with d | d <;> simp [agreeAt_iff, side, ofPair, d, next, Nat.add_assoc, add_add_cancel_left]

/-- The entries of two consecutive rounds determine the vertex between them. -/
theorem agreeAt_of_rounds (next : j.val = i + 1) (h : t.round i = t'.round i) (h' : t.round j = t'.round j) :
    t.AgreeAt t' j :=
  (t.agreeAt_ofPair next).symm.trans (h ▸ h' ▸ t'.agreeAt_ofPair next)

/-! ## Everything is linear -/

variable [AddCommGroup V'] [Module F2 V'] (f : V →ₗ[F2] V')

theorem map_side (t : Trace net V) (i : ℕ) (b : Bool) : f (t.side i b) = (t.map f).side i b := by
  cases b <;> simp [side, apply_ite f]

theorem map_offset (t : Trace net V) (i : ℕ) (back : Bool) : f (t.offset i back) = (t.map f).offset i back := by
  cases back <;> simp [offset, apply_ite f]

theorem map_round (t : Trace net V) (i : Fin net.r) : (t.round i).map f = (t.map f).round i :=
  round_ext_iff.2 ⟨rfl, t.map_side f i false, t.map_side f i true⟩

theorem map_cipher (t : Trace net V) : t.cipher.map f = (t.map f).cipher :=
  Entry.ext rfl (funext fun p => by cases p <;> rfl)

theorem map_ofPair (w w' : net.Round V) : (ofPair w w').map f = ofPair (w.map f) (w'.map f) :=
  Trace.ext rfl (by simp [ofPair, Entry.map, apply_ite f])
    (funext fun c => by simp [ofPair, Entry.map, apply_ite f]; rfl)

theorem map_ofCipher (e : net.Cipher V) : (ofCipher e).map f = ofCipher (e.map f) :=
  Trace.ext rfl (by simp [ofCipher, Entry.map, apply_dite f])
    (funext fun c => by simp [ofCipher, Entry.map, apply_dite f])

end Trace
end QuantumIdealCipher
