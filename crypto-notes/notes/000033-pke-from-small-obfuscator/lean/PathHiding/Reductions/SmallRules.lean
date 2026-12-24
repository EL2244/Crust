import PathHiding.Reductions.Attribute
import Shared.Cryptography.Indist

/-!
# Small numbers and small circuits

The paper calls a number or a circuit *small* if it is bounded by a power of the parameters, with an absolute exponent.
Here `B` stands for the parameters and `k` for the exponent. A claim that something is small begins with `∃ k`, before
all other quantifiers. The tactic `small` finds the exponent by applying the rules of this file.
-/

noncomputable section
namespace PathHiding
open Complexity

/-- The number `n` is at most the `k`-th power of `B + 2`. -/
structure AtMost (B k n : ℕ) : Prop where
  le : n ≤ (B + 2) ^ k

/-- The map `f` has a circuit whose size is at most the `k`-th power of `B + 2`. -/
structure Small {X Y : Type} [Bits X] [Bits Y] (B k : ℕ) (f : X → Y) : Prop where
  hasCirc : HasCirc f ((B + 2) ^ k)

open Classical in
/-- A small circuit decides `p`. -/
structure SmallTest {X : Type} [Bits X] (B k : ℕ) (p : X → Prop) : Prop where
  small : Small B k fun x => if p x then (1 : F2) else 0

variable {B B' i j k l m n s : ℕ} {X Y Z ι κ : Type} [Bits X] [Bits Y] [Bits Z]

namespace AtMost

theorem of_le (le : m ≤ n) (h : AtMost B k n) : AtMost B k m := ⟨le.trans h.le⟩

theorem mono (h : AtMost B j n) (le : j ≤ k) : AtMost B k n := ⟨h.le.trans (Nat.pow_le_pow_right (by omega) le)⟩

theorem of_le_base (le : n ≤ B) : AtMost B 1 n := ⟨by rw [pow_one]; omega⟩

theorem const (n : ℕ) : AtMost B n n := ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) n)⟩

@[small_rule] theorem mul (hm : AtMost B j m) (hn : AtMost B k n) : AtMost B (j + k) (m * n) :=
  ⟨pow_add (B + 2) j k ▸ Nat.mul_le_mul hm.le hn.le⟩

@[small_rule] theorem add (hm : AtMost B j m) (hn : AtMost B k n) : AtMost B (j + k + 1) (m + n) := by
  have := (hm.mono (j.le_add_right k)).le
  have := (hn.mono (k.le_add_left j)).le
  exact ⟨by rw [pow_succ, mul_add]; omega⟩

@[small_rule] theorem pow (h : AtMost B j n) : AtMost B (j * k) (n ^ k) :=
  ⟨pow_mul (B + 2) j k ▸ Nat.pow_le_pow_left h.le k⟩

@[small_rule] theorem sub (h : AtMost B k m) : AtMost B k (m - n) := h.of_le (m.sub_le n)

@[small_rule] theorem val {i : Fin n} (h : AtMost B k n) : AtMost B k i := h.of_le i.2.le

/-- A number that is small in terms of a small number is small. -/
theorem rebase (h : AtMost B' k n) (hB : AtMost B j (B' + 2)) : AtMost B (j * k) n := hB.pow.of_le h.le

@[small_rule] theorem card_F2 : AtMost B 2 (Nat.card F2) := (const 2).of_le (by simp)

@[small_rule] theorem card_unit : AtMost B 1 (Nat.card Unit) := (const 1).of_le (by simp)

@[small_rule] theorem card_fin (h : AtMost B k n) : AtMost B k (Nat.card (Fin n)) := h.of_le (by simp)

@[small_rule] theorem card_str (h : AtMost B k (2 ^ n)) : AtMost B k (Nat.card (Fin n → F2)) := h.of_le (by simp)

@[small_rule] theorem card_idx (h : AtMost B k (len X)) : AtMost B k (Nat.card (Idx X)) := h

@[small_rule] theorem card_prod (h : AtMost B k (Nat.card ι * Nat.card κ)) : AtMost B k (Nat.card (ι × κ)) :=
  h.of_le (Nat.card_prod ι κ).le

@[small_rule] theorem card_sum [Finite ι] [Finite κ] (h : AtMost B k (Nat.card ι + Nat.card κ)) :
    AtMost B k (Nat.card (ι ⊕ κ)) := h.of_le Nat.card_sum.le

@[small_rule] theorem len_F2 : AtMost B 1 (len F2) := (const 1).of_le (by simp)

@[small_rule] theorem len_prod (h : AtMost B k (len X + len Y)) : AtMost B k (len (X × Y)) := h.of_le (by simp)

@[small_rule] theorem len_pi [Finite ι] {Y : ι → Type} [∀ i, Bits (Y i)] (few : AtMost B j (Nat.card ι))
    (h : ∀ i, AtMost B k (len (Y i))) : AtMost B (j + k) (len (∀ i, Y i)) := by
  have := Fintype.ofFinite ι
  refine (few.mul ⟨le_rfl⟩).of_le ?_
  rw [Complexity.len_pi]
  simpa using Finset.sum_le_sum (s := .univ) fun i _ => (h i).le

end AtMost

theorem hasCirc_zero {f : X → Y} (h : IsProj f) : HasCirc f 0 := h.hasCirc

namespace Small
variable {f g : X → Y}

theorem of_hasCirc (h : HasCirc f s) (hs : AtMost B k s) : Small B k f := ⟨h.mono hs.le⟩

theorem mono (h : Small B j f) (le : j ≤ k) : Small B k f := of_hasCirc h.hasCirc (.mono ⟨le_rfl⟩ le)

theorem congr (h : Small B k f) (eq : ∀ x, g x = f x) : Small B k g := ⟨h.hasCirc.congr eq⟩

theorem id : Small B 0 fun x : X => x := ⟨IsProj.id.hasCirc⟩

theorem const {y : Y} : Small B 0 fun _ : X => y := ⟨(IsProj.const y).hasCirc⟩

theorem comp {F : Y → Z} (h : HasCirc F s) (f : X → Y) {B j k : ℕ} (hs : AtMost B j s) (hf : Small B k f) :
    Small B (j + k + 1) fun x => F (f x) := of_hasCirc (h.comp hf.hasCirc) (hs.add ⟨le_rfl⟩)

theorem proj {F : Y → Z} (h : IsProj F) (hf : Small B k f) : Small B k fun x => F (f x) := ⟨h.comp_circ hf.hasCirc⟩

@[small_rule] theorem fst {f : X → Y × Z} (h : Small B k f) : Small B k fun x => (f x).1 := h.proj IsProj.id.fst

@[small_rule] theorem snd {f : X → Y × Z} (h : Small B k f) : Small B k fun x => (f x).2 := h.proj IsProj.id.snd

@[small_rule] theorem pair {g : X → Z} (hf : Small B j f) (hg : Small B k g) :
    Small B (j + k + 1) fun x => (f x, g x) := of_hasCirc (hf.hasCirc.prodMk hg.hasCirc) (.add ⟨le_rfl⟩ ⟨le_rfl⟩)

@[small_rule] theorem bit {p : Idx Y} (h : Small B k f) : Small B k fun x => bit p (f x) := h.proj (IsProj.id.bit p)

@[small_rule] theorem bits (h : Small B k f) : Small B k fun x => bits (f x) := h.proj IsProj.id.bits

theorem pi [Finite ι] {Y : ι → Type} [∀ i, Bits (Y i)] {f : X → ∀ i, Y i} (few : AtMost B j (Nat.card ι))
    (h : ∀ i, Small B k fun x => f x i) : Small B (j + k) f :=
  have := Fintype.ofFinite ι
  of_hasCirc (.pi_const fun i => (h i).hasCirc) (Nat.card_eq_fintype_card (α := ι) ▸ few.mul ⟨le_rfl⟩)

/-- Reading a fixed entry of a table. -/
theorem entry [Finite ι] {Y : ι → Type} [∀ i, Bits (Y i)] (f : X → ∀ i, Y i) (i : ι) {B k : ℕ} (h : Small B k f) :
    Small B k fun x => f x i := h.proj (IsProj.apply i)

/-- Reading an entry whose index is computed. -/
theorem lookup [Finite Z] [Faithful Z] (f : X → Z → Y) (g : X → Z) {B j k l : ℕ}
    (few : AtMost B l (Nat.card Z * (len Z + 2 * len Y))) (hf : Small B j f) (hg : Small B k g) :
    Small B (j + k + 1 + l + 1) fun x => f x (g x) :=
  have := Fintype.ofFinite Z
  of_hasCirc (hf.hasCirc.lookup hg.hasCirc) (.add (.add ⟨le_rfl⟩ ⟨le_rfl⟩) (Nat.card_eq_fintype_card (α := Z) ▸ few))

@[small_rule] theorem add [AddCommGroup Y] [LinearBits Y] (hf : Small B j f) (hg : Small B k g)
    (short : AtMost B l (len Y)) : Small B (j + k + 1 + l + 1) fun x => f x + g x :=
  of_hasCirc (hf.hasCirc.add hg.hasCirc) (.add (.add ⟨le_rfl⟩ ⟨le_rfl⟩) short)

@[small_rule] theorem mul {f g : X → F2} (hf : Small B j f) (hg : Small B k g) :
    Small B (j + k + 1 + 1 + 1) fun x => f x * g x :=
  of_hasCirc (hf.hasCirc.mul hg.hasCirc) (.add (j := j + k + 1) (k := 1) (.add ⟨le_rfl⟩ ⟨le_rfl⟩) (.const 1))

@[small_rule] theorem sum [AddCommGroup Y] [LinearBits Y] [Fintype ι] {f : ι → X → Y} (few : AtMost B j (Nat.card ι))
    (h : ∀ i, Small B k (f i)) (short : AtMost B l (len Y)) : Small B (j + (k + l + 1)) fun x => ∑ i, f i x :=
  of_hasCirc (.sum _ fun i _ => (h i).hasCirc) (.mul (by simpa using few) (.add ⟨le_rfl⟩ short))

@[small_rule] theorem dotProduct [Fintype ι] {f g : X → ι → F2} (h : Small B k fun x => ∑ i, f x i * g x i) :
    Small B k fun x => f x ⬝ᵥ g x := h

/-- A choice that does not depend on the input. -/
@[small_rule] theorem dite {c : Prop} {_ : Decidable c} {f : c → X → Y} {g : ¬c → X → Y} (hf : ∀ h, Small B j (f h))
    (hg : ∀ h, Small B k (g h)) : Small B (j + k) fun x => if h : c then f h x else g h x := by
  by_cases h : c
  · simpa only [dite_eq_left h] using (hf h).mono (j.le_add_right k)
  · simpa only [dite_eq_right h] using (hg h).mono (k.le_add_left j)

@[small_rule] theorem ite_const {c : Prop} {d : Decidable c} (hf : Small B j f) (hg : Small B k g) :
    Small B (j + k) fun x => if c then f x else g x := @dite _ _ _ _ _ _ _ c d _ _ (fun _ => hf) fun _ => hg

@[small_rule] theorem ite {p : X → Prop} {_ : ∀ x, Decidable (p x)} (hp : SmallTest B i p) (hf : Small B j f)
    (hg : Small B k g) (short : AtMost B l (3 * len Y)) :
    Small B (i + j + 1 + k + 1 + l + 1) fun x => if p x then f x else g x :=
  (of_hasCirc (hp.small.hasCirc.ite hf.hasCirc hg.hasCirc) (.add (.add (.add ⟨le_rfl⟩ ⟨le_rfl⟩) ⟨le_rfl⟩) short)).congr
    fun x => by by_cases h : p x <;> simp [h]

@[small_rule] theorem update [Finite ι] {_ : DecidableEq ι} {f : X → ι → Y} {i : ι}
    (h : Small B k fun x => (f x, g x)) : Small B k fun x => Function.update (f x) i (g x) :=
  h.proj (IsProj.update i IsProj.id.fst IsProj.id.snd)

@[small_rule] theorem single [Finite ι] {_ : DecidableEq ι} [Zero Y] {i : ι} (h : Small B k f) :
    Small B k fun x => (Pi.single i (f x) : ι → Y) := h.proj (IsProj.update i (.const 0) .id)

end Small

namespace SmallTest
variable {p q : X → Prop}

theorem const {c : Prop} : SmallTest B 0 fun _ : X => c := ⟨.const⟩

@[small_rule] theorem eq [Faithful Y] {f g : X → Y} (hf : Small B j f) (hg : Small B k g)
    (short : AtMost B l (2 * len Y)) : SmallTest B (j + k + 1 + l + 1) fun x => f x = g x :=
  open Classical in ⟨.of_hasCirc (hf.hasCirc.eqTest hg.hasCirc) (.add (.add ⟨le_rfl⟩ ⟨le_rfl⟩) short)⟩

@[small_rule] theorem and (hp : SmallTest B j p) (hq : SmallTest B k q) :
    SmallTest B (j + k + 1 + 1 + 1) fun x => p x ∧ q x :=
  ⟨(hp.small.mul hq.small).congr fun x => by by_cases h : p x <;> by_cases h' : q x <;> simp [h, h']⟩

@[small_rule] theorem not (hp : SmallTest B k p) : SmallTest B (k + 0 + 1 + 1 + 1) fun x => ¬p x :=
  ⟨(hp.small.add (.const (y := 1)) .len_F2).congr fun x => by by_cases h : p x <;> simp [h] <;> rfl⟩

end SmallTest
end PathHiding
