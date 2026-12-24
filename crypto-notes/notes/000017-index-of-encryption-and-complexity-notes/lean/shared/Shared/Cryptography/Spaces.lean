import Shared.Complexity.PolyTime.Bits.Space
import Shared.Cryptography.Definitions.Attackers

/-! # Numbers, residues and optional values as bit strings

Their bits determine them, and can be read and written in polynomial time. -/

noncomputable section
namespace Cryptography
open Complexity

theorem eq_of_binary_digits {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : ∀ i : Fin k, ((x / 2 ^ i.val : ℕ) : F2) = (y / 2 ^ i.val : ℕ)) : x = y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i k with lt | ge
  · have := congrArg ZMod.val (h ⟨i, lt⟩)
    rw [ZMod.val_natCast, ZMod.val_natCast] at this
    simp only [Nat.testBit_eq_decide_div_mod_eq, this]
  · have le := Nat.pow_le_pow_right two_pos ge
    rw [Nat.testBit_lt_two_pow (hx.trans_le le), Nat.testBit_lt_two_pow (hy.trans_le le)]

section
variable {n q : ℕ} [NeZero q] {X : Type} [Bits X]

instance : Faithful (Fin n) := ⟨fun x y h => Fin.ext (eq_of_binary_digits
  (x.2.trans_le (Nat.le_pow_clog one_lt_two n)) (y.2.trans_le (Nat.le_pow_clog one_lt_two n)) (congrFun h))⟩

instance (priority := low) : Faithful (ZMod q) := ⟨fun x y h => ZMod.val_injective q (eq_of_binary_digits
  (x.val_lt.trans_le (Nat.le_pow_clog one_lt_two q)) (y.val_lt.trans_le (Nat.le_pow_clog one_lt_two q)) (congrFun h))⟩

instance [Faithful X] : Faithful (Option X) := ⟨by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact absurd (congrFun h (.inl ())) (by decide : (0 : F2) ≠ 1)
  · exact absurd (congrFun h (.inl ())) (by decide : (1 : F2) ≠ 0)
  · exact congrArg some (Faithful.inj (funext fun i => congrFun h (.inr i)))⟩

instance : Coded (Idx (Fin n)) := inferInstanceAs (Coded (Fin (Nat.clog 2 n)))
instance (priority := low) : Coded (Idx (ZMod q)) := inferInstanceAs (Coded (Fin (Nat.clog 2 q)))
instance [Coded (Idx X)] : Coded (Idx (Option X)) := inferInstanceAs (Coded (Unit ⊕ Idx X))

@[simp] theorem len_fin : len (Fin n) = Nat.clog 2 n := Nat.card_fin _
@[simp] theorem len_zmod : len (ZMod q) = Nat.clog 2 q := Nat.card_fin _
@[simp] theorem len_option : len (Option X) = 1 + len X :=
  (Nat.card_sum (α := Unit) (β := Idx X)).trans (congrArg (· + len X) Nat.card_unique)

end

universe u
variable {α : Type u} {e : α → Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]

/-- In a type of polynomial size, an element can be found from its bits by trying all elements. -/
theorem pspace_of_listed [∀ a, Finite (X a)] [∀ a, Faithful (X a)] (all : Listed e X) (idx : Listed e fun a => Idx (X a))
    (read : PBits e X) : PSpace e X := by
  let code (p : Σ a, X a) : Tree := .node (e p.1) (enc (bits p.2))
  have base : PTree code fun p => e p.1 := PTree.self.fst
  have table : PTime code fun p => bits p.2 := PTree.self.snd
  have base' : PTree (ext code fun p => X p.1) fun q => e q.1.1 := base.pull _ ptree_ext
  exact ⟨idx, read, PTime.of_unique (p := fun (p : Σ a, X a) (y : X p.1) => bits y = bits p.2) (all.pull _ base)
    (.eq (.bits (read.pull _ base') (idx.pull _ base') .var) table.weaken) fun _ _ => Faithful.inj.eq_iff⟩

@[ptime] theorem pspace_matrix {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]
    (rows : Listed e ι) (columns : Listed e κ) (h : PSpace e X) : PSpace e fun a => Matrix (ι a) (κ a) (X a) :=
  PSpace.arrow rows (.arrow columns h)

theorem ptime_digit {x i : α → ℕ} (hx : PTime e x) (hi : PTime e i) : PTime e fun a => ((x a / 2 ^ i a : ℕ) : F2) := by
  have : PTime e fun a => x a / 2 ^ i a := .div_pow hx (.const 2) hi
  ptime

@[ptime] theorem pspace_fin {n : α → ℕ} (hn : PTime e n) : PSpace e fun a => Fin (n a) :=
  pspace_of_listed (.fin hn) (Listed.fin (n := fun a => Nat.clog 2 (n a)) (by ptime))
    (ptime_digit (e := ext e fun a => Fin (n a) × Fin (Nat.clog 2 (n a))) (x := fun p => p.2.1.val) (i := fun p => p.2.2.val)
      (by ptime) (by ptime))

@[ptime] theorem pspace_zmod {q : α → ℕ} [∀ a, NeZero (q a)] (hq : PTime e q) : PSpace e fun a => ZMod (q a) :=
  pspace_of_listed (.zmod hq) (Listed.fin (n := fun a => Nat.clog 2 (q a)) (by ptime))
    (ptime_digit (e := ext e fun a => ZMod (q a) × Fin (Nat.clog 2 (q a))) (x := fun p => p.2.1.val) (i := fun p => p.2.2.val)
      (by ptime) (by ptime))

@[ptime] theorem pspace_option (h : PSpace e X) : PSpace e fun a => Option (X a) := by
  classical
  have read := h.read
  have reads : PTime (ext e fun a => Option (X a) × (Unit ⊕ Idx (X a))) fun p =>
      (p.2.1.elim 0 fun x => p.2.2.elim (fun _ => 1) (bit · x) : F2) := by ptime
  refine ⟨Listed.sum (.const Unit) h.idx, reads, ?_⟩
  let code (p : Σ a, Option (X a)) : Tree := .node (e p.1) (enc (bits p.2))
  have base : PTree code fun p => e p.1 := PTree.self.fst
  have table : PTime code fun p (i : Unit ⊕ Idx (X p.1)) => bits p.2 i := PTree.self.snd
  have flag : PDec code fun p => p.2.isSome :=
    (PDec.eq (PTime.app _ (fun _ => .inl ()) table (PTime.const ()).inl) (.const 1)).congr fun ⟨a, o⟩ => by
      cases o
      exacts [iff_of_false (by simp) (by decide : (0 : F2) ≠ 1), iff_of_true rfl rfl]
  have value : PTime (sub code fun p => p.2.isSome) fun p => p.1.2.get p.2 :=
    (h.pull _ (base.pull _ ptree_sub)).of_bits
      ((PTime.app _ (fun q => .inr q.2) table.restrict.weaken PTime.var.inr).congr fun ⟨⟨⟨a, some x⟩, _⟩, i⟩ => rfl)
  exact flag.branch (PTree.congr value.some fun p => by simp)
    ((PTree.const .nil).congr fun ⟨⟨a, o⟩, ho⟩ => by cases o; exacts [rfl, absurd rfl ho])

end Cryptography
