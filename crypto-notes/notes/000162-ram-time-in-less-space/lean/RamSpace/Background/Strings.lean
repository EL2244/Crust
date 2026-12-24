import RamSpace.Background.Data
import RamSpace.Definitions

/-!
# Strings in small space

A short string is held as a number. A long one, such as the input, is never held: `Γ.Reads z` says that each of its bits is
computed on demand.
-/

namespace RamSpace

/-! ## Reading numbers and words from the front of a string -/

def leadingOnes (z : List Bool) : ℕ := (z.takeWhile id).length

/-- What follows the first zero. -/
def afterUnary (z : List Bool) : List Bool := z.drop (leadingOnes z + 1)

/-- The number whose binary digits are the first `w` bits. -/
def readNumber (w : ℕ) (z : List Bool) : ℕ := Nat.ofBits fun j : Fin w => z[j.val]?.getD false

def readWord (w : ℕ) (z : List Bool) : Word w := .ofFnLE fun j => z[j.val]?.getD false

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

@[simp] theorem length_wordBits {w : ℕ} (u : Word w) : (wordBits u).length = w := by simp [wordBits]

@[simp] theorem leadingOnes_unary (n : ℕ) (z : List Bool) : leadingOnes (unary n ++ z) = n := by simp [leadingOnes, unary]

@[simp] theorem afterUnary_unary (n : ℕ) (z : List Bool) : afterUnary (unary n ++ z) = z := by
  rw [afterUnary, leadingOnes_unary, List.drop_left' (length_unary n)]

theorem leadingOnes_le (z : List Bool) : leadingOnes z ≤ z.length := (List.takeWhile_sublist _).length_le

theorem leadingOnes_first (z : List Bool) : ∀ i ≤ leadingOnes z, z[i]? ≠ some true ↔ i = leadingOnes z := by
  induction z with
  | nil => simp [leadingOnes]
  | cons b z ih => cases b <;> rintro (_ | i) <;> simp_all [leadingOnes]

@[simp] theorem readWord_append {w : ℕ} (u : Word w) (z : List Bool) : readWord w (wordBits u ++ z) = u := by
  ext j hj
  simp [readWord, wordBits, List.getElem?_append_left, hj]

@[simp] theorem readWord_wordBits {w : ℕ} (u : Word w) : readWord w (wordBits u) = u := by
  simpa only [List.append_nil] using readWord_append u []

theorem getElem?_bits (n i : ℕ) : n.bits[i]? = if i < Nat.size n then some (n.testBit i) else none := by
  rw [← Nat.size_eq_bits_len, Nat.testBit_eq_inth, List.getI]
  grind

theorem readNumber_bits (n : ℕ) (z : List Bool) : readNumber n.bits.length (n.bits ++ z) = n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [readNumber, Nat.testBit_ofBits, Nat.testBit_eq_inth, List.getI, Bool.default_bool]
    grind

theorem length_le_size (z : List Bool) : z.length ≤ size z := by
  suffices 2 ^ z.length ≤ stringNumber z + 1 from (Nat.pow_le_pow_iff_right (by decide)).1 (this.trans (Nat.lt_size_self _))
  induction z with
  | nil => decide
  | cons b z ih => rw [stringNumber, List.length_cons, pow_succ]; omega

theorem size_string_le (z : List Bool) : size z ≤ z.length + 1 := by
  suffices stringNumber z + 1 < 2 ^ (z.length + 1) from Nat.size_le.2 (Nat.lt_of_succ_lt this)
  induction z with
  | nil => decide
  | cons b z ih => have := b.toNat_lt; rw [stringNumber, List.length_cons, pow_succ]; omega

namespace Context

variable {α : Type} {γ : α → Type} [∀ a, Numbered (γ a)] {Γ : Context α} {n : α → ℕ} {b : α → Bool} {y z : α → List Bool}

/-! ## Short strings -/

@[space_rule] theorem Computes.cons (hb : Γ.Computes b) (hz : Γ.Computes z) : Γ.Computes fun a => b a :: z a :=
  (((Computes.const 2).mul hz.num).add hb.num).succ

@[space_rule] theorem Computes.tail (h : Γ.Computes z) : Γ.Computes fun a => (z a).tail :=
  ((h.num.sub (.const 1)).div (.const 2)).of_num fun a => by
    rcases z a with _ | ⟨b, l⟩
    exacts [rfl, by have := b.toNat_lt; simp only [num, stringNumber, List.tail]; omega]

@[space_rule] theorem Computes.head? (h : Γ.Computes z) : Γ.Computes fun a => (z a).head? :=
  (h.num.sub ((Computes.const 2).mul h.tail.num)).of_num fun a => by
    rcases z a with _ | ⟨b, l⟩
    exacts [rfl, by simp only [num, stringNumber, List.tail, List.head?, Option.elim]; omega]

/-! ## Long strings -/

/-- The length of `z` and each of its bits are computed. -/
structure Reads (Γ : Context α) (z : α → List Bool) : Prop where
  length : Γ.Computes fun a => (z a).length
  cell : (Γ.ext fun _ => ℕ).Computes fun p => (z p.1)[p.2]?

attribute [space_rule] Reads.length

theorem Reads.pull {α' : Type} {Δ : Context α'} {φ : α' → α} (h : Γ.Reads z) (e : Δ.Extends Γ φ) : Δ.Reads fun a => z (φ a) :=
  ⟨h.length.pull e, h.cell.pull (e.weaken.ext .var)⟩

theorem Reads.weaken (h : Γ.Reads z) : (Γ.ext γ).Reads fun p => z p.1 := h.pull Extends.refl.weaken

theorem Reads.congr (h : Γ.Reads z) (eq : ∀ a, y a = z a) : Γ.Reads y := funext eq ▸ h

@[space_rule] theorem Reads.getElem? (h : Γ.Reads z) (hn : Γ.Computes n) : Γ.Computes fun a => (z a)[n a]? :=
  h.cell.pull (Extends.refl.ext hn)

/-- The input is read, if there is room for a position in it. -/
theorem Reads.input (fits : Γ.Fits fun a => Nat.size (Γ.input a).length) : Γ.Reads Γ.input :=
  ⟨.least (fun a i => (Γ.input a)[i]? = none) (fun a i le => by rw [List.getElem?_eq_none_iff]; omega) fits
    ((Computes.cell (Γ := Γ.ext fun a => Fin ((Γ.input a).length + 1)) (.finVal .var)).eq .none), .cell .var⟩

theorem Computes.reads (h : Γ.Computes z) : Γ.Reads z := by
  have fits := h.fits.of_le fun a => length_le_size (z a)
  have drop : (Γ.ext fun _ => ℕ).Computes fun p => (z p.1).drop p.2 :=
    .recurrence (fun p i => (z p.1).drop i) (fun _ _ l => l.tail) (fun _ _ => List.tail_drop.symm) (fits.add (.const 1)).weaken
      (fun _ _ _ => (size_string_le _).trans (by simp)) .var h.weaken (by space)
  have cell : (Γ.ext fun _ => ℕ).Computes fun p => (z p.1)[p.2]? := drop.head?.congr fun _ => List.head?_drop.symm
  exact ⟨.least (fun a i => (z a)[i]? = none) (fun a i le => by rw [List.getElem?_eq_none_iff]; omega)
    (fits.of_le fun _ => natSize_le_self _) ((cell.pull (Extends.refl.weaken.ext (.finVal .var))).eq .none), cell⟩

theorem Reads.const (z : List Bool) : Γ.Reads fun _ => z := (Computes.const z).reads

theorem Reads.computes (h : Γ.Reads z) (fits : Γ.Fits fun a => (z a).length) : Γ.Computes z := by
  refine (Computes.recurrence (fun a i => (z a).drop ((z a).length - i))
    (fun a i l => (z a)[(z a).length - (i.val + 1)]?.getD false :: l) (fun a i => ?_) (fits.add (.const 1))
    (fun _ _ _ => (size_string_le _).trans (by simp)) h.length ((Computes.const []).congr (by simp)) (by space)).congr (by simp)
  have lt : (z a).length - (i.val + 1) < (z a).length := by omega
  rw [List.drop_eq_getElem_cons lt, List.getElem?_eq_getElem lt]
  exact congrArg (_ :: List.drop · _) (by omega)

@[space_rule] theorem Reads.append (hy : Γ.Reads y) (hz : Γ.Reads z) : Γ.Reads fun a => y a ++ z a := by
  constructor <;> simp only [List.length_append, List.getElem?_append] <;> space

@[space_rule] theorem Reads.drop (hn : Γ.Computes n) (hz : Γ.Reads z) : Γ.Reads fun a => (z a).drop (n a) := by
  constructor <;> simp only [List.length_drop, List.getElem?_drop] <;> space

@[space_rule] theorem Reads.replicate (hn : Γ.Computes n) (hb : Γ.Computes b) : Γ.Reads fun a => .replicate (n a) (b a) := by
  constructor <;> simp only [List.length_replicate, List.getElem?_replicate] <;> space

@[space_rule] protected theorem Reads.unary (hn : Γ.Computes n) : Γ.Reads fun a => unary (n a) := by
  unfold unary
  space

@[space_rule] protected theorem Reads.wordBits {u : ∀ a, Word (n a)} (hn : Γ.Computes n) (hu : Γ.Computes u) :
    Γ.Reads fun a => wordBits (u a) :=
  ⟨hn.congr fun _ => length_wordBits _,
    .congr (f := fun p => if p.2 < n p.1 then some ((u p.1).getLsbD p.2) else none) (by space) fun p => by
      split <;> simp_all [wordBits]⟩

@[space_rule] protected theorem Reads.leadingOnes (h : Γ.Reads z) : Γ.Computes fun a => leadingOnes (z a) :=
  .least (fun a i => (z a)[i]? ≠ some true) (fun _ => leadingOnes_first _)
    (h.length.fits.of_le fun _ => Nat.size_le_size (leadingOnes_le _)) (by space)

@[space_rule] protected theorem Reads.afterUnary (h : Γ.Reads z) : Γ.Reads fun a => afterUnary (z a) :=
  .drop h.leadingOnes.succ h

@[space_rule] protected theorem Reads.readNumber (h : Γ.Reads z) (hn : Γ.Computes n) (fits : Γ.Fits n) :
    Γ.Computes fun a => readNumber (n a) (z a) := hn.ofBits fits (by space)

@[space_rule] protected theorem Reads.readWord (h : Γ.Reads z) (hn : Γ.Computes n) (fits : Γ.Fits n) :
    Γ.Computes fun a => readWord (n a) (z a) := hn.ofFnLE fits (by space)

end Context

end RamSpace
