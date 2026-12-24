import RamSpace.Background.Arithmetic

/-! # Pairs, tables, words and residues in small space -/

namespace RamSpace.Context

open Finset

variable {α : Type} {β γ ι : α → Type} [∀ a, Numbered (β a)] [∀ a, Numbered (γ a)] [∀ a, Numbered (ι a)]
  {Γ : Context α} {m n : α → ℕ}

/-! ## Bits, options and pairs -/

@[space_rule] theorem Computes.boolToNat {b : α → Bool} (h : Γ.Computes b) : Γ.Computes fun a => (b a).toNat := h

@[space_rule] theorem Computes.subtypeVal {p : ∀ a, β a → Prop} {f : ∀ a, {b // p a b}} (h : Γ.Computes f) :
    Γ.Computes fun a => (f a).val := h

@[space_rule] protected theorem Computes.none : Γ.Computes fun a => (none : Option (β a)) := Computes.const 0

@[space_rule] protected theorem Computes.some {f : ∀ a, β a} (h : Γ.Computes f) : Γ.Computes fun a => some (f a) := h.num.succ

@[space_rule] theorem Computes.getD {o : ∀ a, Option (β a)} {f : ∀ a, β a} (ho : Γ.Computes o) (hf : Γ.Computes f) :
    Γ.Computes fun a => (o a).getD (f a) :=
  (Computes.ite (ho.num.eq (.const 0)) hf.num (ho.num.sub (.const 1))).of_num fun a => by cases o a <;> rfl

@[space_rule] protected theorem Computes.pairNumber (hm : Γ.Computes m) (hn : Γ.Computes n) :
    Γ.Computes fun a => pairNumber (m a) (n a) := by
  unfold pairNumber
  space

theorem Computes.of_pairNumber (h : Γ.Computes fun a => pairNumber (m a) (n a)) : Γ.Computes m ∧ Γ.Computes n := by
  have fits : Γ.Fits fun a => Nat.size (m a) := h.fits.of_le fun a =>
    Nat.size_le_size ((Nat.lt_size_self _).le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have length : Γ.Computes fun a => Nat.size (m a) :=
    .least _ (fun a _ => pairNumber_odd_iff (n a)) (fits.of_le fun _ => natSize_le_self _)
      (((h.weaken.div_pow (.const 2) (.finVal .var)).mod (.const 2)).eq (.const 1))
  exact ⟨.congr (by space) fun a => (pairNumber_left (m a) (n a)).symm,
    .congr (by space) fun a => (pairNumber_right (m a) (n a)).symm⟩

@[space_rule] theorem Computes.pair {f : ∀ a, β a} {g : ∀ a, γ a} (hf : Γ.Computes f) (hg : Γ.Computes g) :
    Γ.Computes fun a => (f a, g a) := hf.num.pairNumber hg.num

@[space_rule] theorem Computes.fst {f : ∀ a, β a × γ a} (h : Γ.Computes f) : Γ.Computes fun a => (f a).1 :=
  (of_pairNumber (m := fun a => num (f a).1) (n := fun a => num (f a).2) h).1

@[space_rule] theorem Computes.snd {f : ∀ a, β a × γ a} (h : Γ.Computes f) : Γ.Computes fun a => (f a).2 :=
  (of_pairNumber (m := fun a => num (f a).1) (n := fun a => num (f a).2) h).2

/-! ## Words -/

@[space_rule] theorem Computes.wordToNat {u : ∀ a, BitVec (n a)} (h : Γ.Computes u) : Γ.Computes fun a => (u a).toNat := h

@[space_rule] theorem Computes.wordOfNat (hn : Γ.Computes n) (fits : Γ.Fits n) (hm : Γ.Computes m) :
    Γ.Computes fun a => BitVec.ofNat (n a) (m a) := (hm.mod (hn.two_pow fits)).of_num fun _ => BitVec.toNat_ofNat ..

@[space_rule] theorem Computes.ofFnLE {b : ∀ a, Fin (n a) → Bool} (hn : Γ.Computes n) (fits : Γ.Fits n)
    (h : (Γ.ext fun a => Fin (n a)).Computes fun p => b p.1 p.2) : Γ.Computes fun a => BitVec.ofFnLE (b a) :=
  (hn.ofBits fits h).of_num fun _ => BitVec.toNat_ofFnLE _

@[space_rule] theorem Computes.getLsbD {u : ∀ a, BitVec (n a)} (h : Γ.Computes u) (hm : Γ.Computes m) :
    Γ.Computes fun a => (u a).getLsbD (m a) := h.wordToNat.testBit hm

/-! ## Finite types whose elements fit -/

section Small

variable [∀ a, Counted (β a)] [∀ a, Counted (ι a)]

/-- The number of elements of `β` is computed. In particular every element fits, and one can go through all of them. -/
def Small (Γ : Context α) (β : α → Type) [∀ a, Numbered (β a)] [∀ a, Counted (β a)] : Prop :=
  Γ.Computes fun a => count (β a)

theorem Small.const (β : Type) [Numbered β] [Counted β] : Γ.Small fun _ => β := Computes.const _

theorem Small.weaken (h : Γ.Small β) : (Γ.ext γ).Small fun p => β p.1 := Computes.weaken h

@[space_rule] protected theorem Small.count (h : Γ.Small β) : Γ.Computes fun a => count (β a) := h

@[space_rule] theorem Small.fin (h : Γ.Computes n) : Γ.Small fun a => Fin (n a) := h

@[space_rule] theorem Small.zmod [∀ a, NeZero (n a)] (h : Γ.Computes n) : Γ.Small fun a => ZMod (n a) := h

@[space_rule] theorem Small.word (h : Γ.Computes n) (fits : Γ.Fits n) : Γ.Small fun a => BitVec (n a) := h.two_pow fits

@[space_rule] theorem Small.option (h : Γ.Small β) : Γ.Small fun a => Option (β a) := Computes.succ h

/-- Tables of `n` entries with `m` bits each. -/
theorem Small.table (h : Γ.Small β) (hn : Γ.Computes n) (bits : ∀ a, count (β a) ≤ 2 ^ m a)
    (fits : Γ.Fits fun a => n a * m a) : Γ.Small fun a => Fin (n a) → β a :=
  Computes.pow h hn <| (fits.add (.const 1)).of_le fun a =>
    natSize_le_succ ((Nat.pow_le_pow_left (bits a) _).trans (pow_mul' 2 (n a) (m a)).ge)

@[space_rule] protected theorem Computes.nth {i : ∀ a, Fin (count (β a))} (h : Γ.Computes i) : Γ.Computes fun a => nth (i a) :=
  h.of_num fun _ => num_nth _

/-- A recurrence in a small type needs no bound. -/
theorem Small.recurrence (h : Γ.Small β) (σ : ∀ a, ℕ → β a) (step : ∀ a, Fin (n a) → β a → β a)
    (eq : ∀ a (i : Fin (n a)), σ a (i + 1) = step a i (σ a i)) (hn : Γ.Computes n) (start : Γ.Computes fun a => σ a 0)
    (hstep : ((Γ.ext fun a => Fin (n a)).ext fun p => β p.1).Computes fun q => step q.1.1 q.1.2 q.2) :
    Γ.Computes fun a => σ a (n a) :=
  .recurrence σ step eq (Computes.fits h) (fun _ _ _ => Nat.size_le_size (num_lt _).le) hn start hstep

theorem Computes.entry (f : ∀ a, Fin (n a) → β a) (i : ∀ a, Fin (n a)) (small : Γ.Small β) (hf : Γ.Computes f)
    (hi : Γ.Computes i) : Γ.Computes fun a => f a (i a) :=
  ((hf.num.div_pow small hi.finVal).mod small).of_num fun a => (ofDigits_digit (fun j => num_lt (f a j)) _).symm

@[space_rule] theorem Computes.table {f : ∀ a, Fin (n a) → β a} (hn : Γ.Computes n) (small : Γ.Small β)
    (all : Γ.Small fun a => Fin (n a) → β a) (h : (Γ.ext fun a => Fin (n a)).Computes fun p => f p.1 p.2) :
    Γ.Computes fun a i => f a i :=
  Computes.ofDigits (d := fun a i => num (f a i)) (fun _ _ => num_lt _) small hn (Computes.fits all) h

end Small

/-! ## Residues -/

section Residues

variable [∀ a, NeZero (n a)] {x y : ∀ a, ZMod (n a)}

@[space_rule] theorem Computes.zmodVal (h : Γ.Computes x) : Γ.Computes fun a => (x a).val := h

@[space_rule] theorem Computes.zmodCast (hn : Γ.Computes n) (hm : Γ.Computes m) : Γ.Computes fun a => (m a : ZMod (n a)) :=
  (hm.mod hn).of_num fun _ => ZMod.val_natCast ..

@[space_rule] theorem Computes.zmodZero : Γ.Computes fun a => (0 : ZMod (n a)) :=
  (Computes.const 0).of_num fun _ => ZMod.val_zero

@[space_rule] theorem Computes.zmodOne (hn : Γ.Computes n) : Γ.Computes fun a => (1 : ZMod (n a)) :=
  (hn.zmodCast (.const 1)).congr fun _ => Nat.cast_one.symm

@[space_rule] theorem Computes.zmodAdd (hn : Γ.Computes n) (hx : Γ.Computes x) (hy : Γ.Computes y) :
    Γ.Computes fun a => x a + y a := ((hx.zmodVal.add hy.zmodVal).mod hn).of_num fun _ => ZMod.val_add ..

@[space_rule] theorem Computes.zmodMul (hn : Γ.Computes n) (hx : Γ.Computes x) (hy : Γ.Computes y) :
    Γ.Computes fun a => x a * y a := ((hx.zmodVal.mul hy.zmodVal).mod hn).of_num fun _ => ZMod.val_mul ..

@[space_rule] theorem Computes.zmodNeg (hn : Γ.Computes n) (hx : Γ.Computes x) : Γ.Computes fun a => -x a :=
  (hn.zmodCast (hn.sub hx.zmodVal)).congr fun a => by
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

@[space_rule] theorem Computes.zmodSub (hn : Γ.Computes n) (hx : Γ.Computes x) (hy : Γ.Computes y) :
    Γ.Computes fun a => x a - y a := (hn.zmodAdd hx (hn.zmodNeg hy)).congr fun _ => sub_eq_add_neg ..

/-- The inverse in a prime field is found by trying all candidates. -/
@[space_rule] theorem Computes.zmodInv [∀ a, Fact (n a).Prime] (hn : Γ.Computes n) (hx : Γ.Computes x) :
    Γ.Computes fun a => (x a)⁻¹ := by
  refine Computes.least (n := fun a => (x a)⁻¹.val) (fun a i => x a = 0 ∨ i * x a = 1) (fun a i le => ?_)
    (hn.fits.of_le fun _ => Nat.size_le_size (ZMod.val_lt _).le) (by space)
  by_cases zero : x a = 0
  · simpa [zero] using le
  · rw [or_iff_right zero, mul_eq_one_iff_eq_inv₀ zero, ← (ZMod.val_injective _).eq_iff,
      ZMod.val_natCast_of_lt (le.trans_lt (ZMod.val_lt _))]

variable [∀ a, Counted (ι a)] [∀ a, Fintype (ι a)] {f : ∀ a, ι a → ZMod (n a)}

@[space_rule] theorem Computes.zmodSum (hn : Γ.Computes n) (small : Γ.Small ι) (h : (Γ.ext ι).Computes fun p => f p.1 p.2) :
    Γ.Computes fun a => ∑ i, f a i :=
  (Computes.sum_fin (f := fun a i => f a (nth i)) hn.fits (fun _ _ => Nat.size_le_size (ZMod.val_lt _).le) small .zmodZero
    (hn.weaken.weaken.zmodAdd (h.pull (Extends.refl.weaken.ext (.nth .var))).weaken .var)).congr
    fun _ => (nth_bijective.sum_comp _).symm

@[space_rule] theorem Computes.zmodProd (hn : Γ.Computes n) (small : Γ.Small ι) (h : (Γ.ext ι).Computes fun p => f p.1 p.2) :
    Γ.Computes fun a => ∏ i, f a i :=
  (Computes.prod_fin (f := fun a i => f a (nth i)) hn.fits (fun _ _ => Nat.size_le_size (ZMod.val_lt _).le) small hn.zmodOne
    (hn.weaken.weaken.zmodMul (h.pull (Extends.refl.weaken.ext (.nth .var))).weaken .var)).congr
    fun _ => (nth_bijective.prod_comp _).symm

end Residues

end RamSpace.Context
