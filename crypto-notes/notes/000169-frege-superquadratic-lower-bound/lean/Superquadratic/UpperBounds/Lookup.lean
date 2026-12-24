import Superquadratic.UpperBounds.Quantifiers
/-!
# Selecting from a memory

Let A be a string of n formulas, thought of as an address. A decision tree of size about 2ⁿ selects the formula at that
address. Anything can be proved by going through the 2ⁿ possible addresses, and once the address is known, a short argument
follows its path through the tree.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable {V : Type} {Γ : Context V} {B : Formula V} {c d e n : ℕ} {A : Fin n → Formula V}
  {f : (Fin n → ZMod 2) → Formula V}

/-- The formula `f a`, for the value a of the string A. -/
def lookup : {n : ℕ} → (Fin n → Formula V) → ((Fin n → ZMod 2) → Formula V) → Formula V
  | 0, _, f => f Fin.elim0
  | _ + 1, A, f =>
    branch (A 0) (lookup (Fin.tail A) fun a => f (Fin.cons 1 a)) (lookup (Fin.tail A) fun a => f (Fin.cons 0 a))

theorem size_lookup_le {M : ℕ} (hA : ∀ k, (A k).size ≤ M) (hf : ∀ a, (f a).size ≤ M) :
    (lookup A f).size + (2 * M + 4) ≤ 2 ^ n * (3 * M + 4) := by
  induction n with
  | zero => have := hf Fin.elim0; rw [lookup]; omega
  | succ n ih =>
    have half x := ih (A := Fin.tail A) (f := fun a => f (Fin.cons x a)) (fun _ => hA _) fun _ => hf _
    have := half 0
    have := half 1
    have := hA 0
    simp only [lookup, branch, Formula.size, pow_succ', mul_assoc]; omega

theorem equal_cons (A : Fin (n + 1) → Formula V) (x : ZMod 2) (a : Fin n → ZMod 2) :
    equal A (constants (Fin.cons x a)) = (A 0 ⇔ .const (x = 1)) ⋏ equal (Fin.tail A) (constants a) := by
  rw [equal, all, List.finRange_succ, List.map_cons, List.map_map]
  rfl

variable [Budget]

/-- Strings of n bits may be used as addresses. -/
class Addressable (n : ℕ) : Prop where
  length_le : n ≤ breadth
  count_le : 2 ^ n ≤ atomSize

theorem Addressable.of_le {n' : ℕ} (h : Addressable n) (le : n' ≤ n) : Addressable n' :=
  ⟨le.trans h.length_le, (Nat.pow_le_pow_right two_pos le).trans h.count_le⟩

instance [h : Addressable n] : Short (List.finRange n) := ⟨by simpa using h.length_le⟩

theorem Sized.lookup [hn : Addressable n] (hA : ∀ k, Sized d (A k)) (hf : ∀ a, Sized d (f a)) :
    Sized (d + 2) (lookup A f) := ⟨
  calc _ ≤ 2 ^ n * (3 * atomSize ^ d + 4) :=
        le_of_add_le_left (size_lookup_le (fun k => (hA k).size_le) fun a => (hf a).size_le)
    _ ≤ 2 ^ n * atomSize ^ (d + 1) := by
        have := atomSize_pow_pos d; have := mul_atomSize_pow_le le_atomSize d; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := mul_atomSize_pow_le hn.count_le _⟩

namespace Derives

/-- **A pass through all the addresses.** -/
theorem by_cases [hn : Addressable n] (hA : ∀ k, Sized e (A k))
    (h : ∀ a, Γ.assume (equal A (constants a)) ⊢[1, e + 3] equal A (constants a) → Γ.assume (equal A (constants a)) ⊢[1, d] B)
    (le : e + 3 ≤ d := by omega) : Γ ⊢[2 ^ n, d + 2] B := by
  have hB : Sized d B := (h 0 (assumption (.equal hA fun _ => .const))).sized
  suffices ∀ c, (∀ a, Γ ⊢[c, d + 1] equal A (constants a) ⇒ B) → Γ ⊢[2 ^ n * (c + 3), d + 1] B from
    (this 1 fun a => suppose (.equal hA fun _ => .const) (h a)).absorb 1
      (Nat.mul_le_mul_left _ (by have := le_breadth; rw [pow_one]; omega))
  clear h
  replace hn : Addressable n := hn
  induction n with
  | zero =>
    exact fun c h => (mp_add (scheme (c := 1) ((.const true ⇒ X 0) ⇒ X 0) [B] (by simpa)) (h 0)).raise (by simp; omega)
  | succ n ih =>
    -- Merge the two cases that differ in the first bit.
    have shorter := hn.of_le n.le_succ
    refine fun c h =>
      (ih (A := Fin.tail A) (fun _ => hA _) shorter (1 + c + 1 + c + 1) fun a => ?_).raise (le_of_eq (by ring))
    have merge := scheme (Γ := Γ) (c := 1) (d := d)
      (((X 0 ⇔ .const false) ⋏ X 1 ⇒ X 2) ⇒ ((X 0 ⇔ .const true) ⋏ X 1 ⇒ X 2) ⇒ X 1 ⇒ X 2)
      [A 0, equal (Fin.tail A) (constants a), B]
      (by simpa using ⟨(hA 0).mono, (Sized.equal (A := Fin.tail A) (fun _ => hA _) fun _ => .const).mono le, hB⟩)
    have zero := h (Fin.cons 0 a)
    have one := h (Fin.cons 1 a)
    rw [equal_cons] at zero one
    exact mp_add (mp_add merge zero) one

/-- **The tree selects the right formula.** -/
theorem lookup_iff [hn : Addressable n] {a : Fin n → ZMod 2} (h : Γ ⊢[1, d] equal A (constants a)) (hf : ∀ a, Sized d (f a)) :
    Γ ⊢[1, d + 23] lookup A f ⇔ f a := by
  have bits := h.bit
  clear h
  refine absorb_chain (n := n) ?_ Nat.one_pos hn.length_le
  replace hn : Addressable n := hn
  induction n with
  | zero => obtain rfl : a = Fin.elim0 := funext (·.elim0); exact (refl (hf _)).mono
  | succ n ih =>
    have shorter := hn.of_le n.le_succ
    have half x : Sized (d + 5) (lookup (Fin.tail A) fun a => f (Fin.cons x a)) :=
      .lookup (fun k => (bits k.succ).sized.of_iff) fun _ => (hf _).mono
    have first : Γ ⊢[1, d + 14] lookup A f ⇔ lookup (Fin.tail A) fun a' => f (Fin.cons (a 0) a') := by
      have bit : Γ ⊢[1, d + 3] A 0 ⇔ .const (a 0 = 1) := bits 0
      obtain value | value := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a 0) <;> rw [value] at bit ⊢
      · exact (branch_false (infer (X 0 ⇔ .const false) ∼(X 0) [A 0] bit) (half 1) (half 0)).mono
      · exact (branch_true (infer (X 0 ⇔ .const true) (X 0) [A 0] bit) (half 1) (half 0)).mono
    have rest := ih (A := Fin.tail A) (f := fun a' => f (Fin.cons (a 0) a')) (a := Fin.tail a) (fun _ => hf _)
      (fun k => bits k.succ) shorter
    rw [Fin.cons_self_tail] at rest
    have step : Γ ⊢[1, d + 21] _ ⇒ lookup A f ⇔ f a :=
      suppose ((half (a 0)).iff (hf a).mono) fun h => (first.weaken.trans h).mono
    exact (step.mp_add rest).raise (by omega)

end Derives
end Superquadratic.UpperBounds
