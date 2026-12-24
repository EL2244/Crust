import Mathlib

/-!
# The schedule of a node, as a word in a monoid

Here `L` and `R` stand for a step of the left and the right stream, and `g` and `s` for the two gadgets. Products are read
from right to left. The lemmas rearrange this word, and are the bookkeeping behind Step 1 of the proof of Lemma 8.9.
-/

namespace SpnFromLpn.Decks

variable {M : Type} [Monoid M] {L R g s : M}

/-- One step on the left, and then `n` steps on the right, each followed by the gadget. -/
def phaseWord (n : ℕ) (L R g : M) : M := (g * R) ^ n * L

/-- `N` phases that cut and one that shuffles, `m` times over, and then a last step on each side. -/
def nodeWord (n m N : ℕ) (L R g s : M) : M := L * R * (phaseWord n L R s * phaseWord n L R g ^ N) ^ m

/-- A relation that respects products respects powers. -/
theorem rel_pow {r : M → M → Prop} (one : r 1 1) (mul : ∀ {a b c d}, r a b → r c d → r (a * c) (b * d)) {a b : M}
    (h : r a b) (n : ℕ) : r (a ^ n) (b ^ n) := by
  induction n with
  | zero => rwa [pow_zero, pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih h

/-- Parts of the steps that commute with everything else can be put off until the end. -/
theorem nodeWord_postpone (n m N : ℕ) {p p' : M} (hp : ∀ x ∈ [L, R, g, s], Commute p x)
    (hp' : ∀ x ∈ [L, R, g, s], Commute p' x) : ∃ j, nodeWord n m N (p * L) (p' * R) g s = j * nodeWord n m N L R g s := by
  let Idle (j : M) : Prop := ∀ x ∈ [L, R, g, s], Commute j x
  let r (a b : M) : Prop := (∀ j, Idle j → Commute j b) ∧ ∃ j, Idle j ∧ a = j * b
  have idle : Idle 1 := fun x _ => .one_left x
  have mul {a b c d} : r a b → r c d → r (a * c) (b * d) := by
    rintro ⟨hb, i, hi, rfl⟩ ⟨hd, j, hj, rfl⟩
    refine ⟨fun k hk => (hb k hk).mul_right (hd k hk), i * j, fun x hx => (hi x hx).mul_left (hj x hx), ?_⟩
    rw [mul_assoc, ← mul_assoc b, ← (hb j hj).eq, mul_assoc, mul_assoc]
  have pow {a b} (h : r a b) := rel_pow (r := r) ⟨fun j _ => .one_right j, 1, idle, (one_mul 1).symm⟩ mul h
  have step {j x} (hj : Idle j) (hx : x ∈ [L, R, g, s]) : r (j * x) x := ⟨fun _ h => h x hx, j, hj, rfl⟩
  have left : r (p * L) L := step hp (by simp)
  have right : r (p' * R) R := step hp' (by simp)
  have phase {x} (hx : x ∈ [L, R, g, s]) : r (phaseWord n (p * L) (p' * R) x) (phaseWord n L R x) :=
    mul (pow (mul (by simpa only [one_mul] using step idle hx) right) n) left
  obtain ⟨-, j, -, h⟩ := mul (mul left right) (pow (mul (phase (x := s) (by simp)) (pow (phase (x := g) (by simp)) N)) m)
  exact ⟨j, h⟩

/-- Suppose that `E` comes afterward. Then `a` may be replaced by `b`, and it does not matter whether `E` came before. -/
structure ActsAs (E a b : M) : Prop where
  eq : E * a = E * b
  forgets : E * a * E = E * a

theorem ActsAs.mul {E a b c d : M} (h : ActsAs E a b) (h' : ActsAs E c d) : ActsAs E (a * c) (b * d) := by
  have insert (x : M) : E * (a * x) = E * a * (E * x) := by rw [← mul_assoc (E * a), h.forgets, mul_assoc]
  exact ⟨by rw [insert, h'.eq, ← insert, ← mul_assoc, h.eq, mul_assoc], by rw [insert, mul_assoc, h'.forgets]⟩

theorem ActsAs.pow {E a b : M} (h : ActsAs E a b) (hE : IsIdempotentElem E) (n : ℕ) : ActsAs E (a ^ n) (b ^ n) :=
  rel_pow (r := ActsAs E) ⟨rfl, by rw [mul_one, hE.eq]⟩ ActsAs.mul h n

variable (hL : IsIdempotentElem L) (hR : IsIdempotentElem R) (comm : Commute L R)
include hL hR comm

/-- Between two steps on the right `g` acts as `w`, and between two steps on the left `w ^ n` acts as `τ`. -/
theorem phaseWord_actsAs {n : ℕ} {w τ : M} (right : R * g * R = R * w) (left : L * w ^ n * L = L * τ) :
    ActsAs (L * R) (phaseWord n L R g) τ := by
  have inner : ActsAs R ((g * R) ^ n) (w ^ n) :=
    .pow ⟨by rw [← mul_assoc, right], by simp only [mul_assoc, hR.eq]⟩ hR n
  have unfold : L * R * phaseWord n L R g = L * (R * (g * R) ^ n) * L := by simp only [phaseWord, mul_assoc]
  constructor
  · rw [unfold, inner.eq, ← mul_assoc, comm.eq, mul_assoc R, mul_assoc R, left, mul_assoc]
  · rw [unfold, mul_assoc _ L, ← mul_assoc L L, hL.eq, comm.eq, ← mul_assoc, mul_assoc L, inner.forgets]

/-- So the whole node acts as the product of what its phases act as. -/
theorem nodeWord_eq {n : ℕ} {τg τs : M} (hg : ActsAs (L * R) (phaseWord n L R g) τg)
    (hs : ActsAs (L * R) (phaseWord n L R s) τs) (m N : ℕ) : nodeWord n m N L R g s = L * R * (τs * τg ^ N) ^ m :=
  have hE := hL.mul_of_commute comm hR
  ((hs.mul (hg.pow hE N)).pow hE m).eq

end SpnFromLpn.Decks
