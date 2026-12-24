import Foundations.PolyTime.Program.Closure
import Foundations.PolyTime.Search.Solve

/-! Builds uniform programs over F2 for equality tests against computed constants and for case distinctions, and
of size 2^(n+1) for polynomial-time functions of n bits when 2^n is polynomially bounded. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree} {X Y ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] {S T : α → ℕ}

/-! ## Tests for equality -/
section
variable [∀ a, Faithful (Y a)] [∀ a, DecidableEq (Y a)] {f g : ∀ a, X a → Y a} (hX : Listed e fun a => Idx (X a))
  (hY : Listed e fun a => Idx (Y a))
include hX hY
private theorem UProg.eqTest_of_bits
    (h : UProg (ext e fun a => Idx (Y a)) (fun p x => bit p.2 (f p.1 x) + bit p.2 (g p.1 x) + 1) fun p => S p.1) :
    UProg e (fun a x => if f a x = g a x then 1 else 0) fun a => len (Y a) * S a :=
  ((UProg.prod_univ (f := fun a j x => bit j (f a x) + bit j (g a x) + 1) hX hY h).congr
    fun _ _ => ite_eq_prod_bits _ _).mono fun a => by rw [card_idx]
theorem UProg.eqTest_const [∀ a, Coded (Y a)] (hf : UProgs e f S) {v : ∀ a, Y a} (hb : PBits e Y) (hv : PTime e v) :
    UProg e (fun a x => if f a x = v a then 1 else 0) fun a => len (Y a) * (S a + 1) :=
  .eqTest_of_bits (g := fun a _ => v a) hX hY
    ((UProg.add_const hf (c := fun p => bit p.2 (v p.1) + 1) (by ptime)).congr fun _ _ => add_assoc ..)
end

/-! ## Definitions by cases -/

theorem UProg.cases_of_indicator [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {f : ∀ a, ι a → X a → F2}
    {c : ∀ a, X a → ι a} (hX : Listed e fun a => Idx (X a)) (hι : Listed e ι)
    (hc : UProg (ext e ι) (fun p x => if c p.1 x = p.2 then 1 else 0) fun p => T p.1)
    (h : UProg (ext e ι) (fun p => f p.1 p.2) fun p => S p.1) :
    UProg e (fun a x => f a (c a x) x) fun a => Fintype.card (ι a) * (T a + S a) + 1 :=
  (UProg.sum_univ (f := fun a v x => (if c a x = v then 1 else 0) * f a v x) (S := fun a => T a + S a) hX hι
    (hc.mul h)).congr (by simp)

section
variable [∀ a, Coded (Y a)] [∀ a, Faithful (Y a)] [∀ a, Fintype (Y a)] (hY : Listed e Y)
  (hI : Listed e fun a => Idx (Y a)) (hb : PBits e Y)
include hY hI hb
theorem UProg.cases {f : ∀ a, Y a → X a → F2} {c : ∀ a, X a → Y a} (hX : Listed e fun a => Idx (X a))
    (hc : UProgs e c T) (h : UProg (ext e Y) (fun p => f p.1 p.2) fun p => S p.1) :
    UProg e (fun a x => f a (c a x) x) fun a => Fintype.card (Y a) * (S a + len (Y a) * (T a + 1)) + 1 := by
  classical
  exact (UProg.cases_of_indicator (T := fun a => len (Y a) * (T a + 1)) hX hY
    (.eqTest_const (hX.pull _ ptree_ext) (hI.pull _ ptree_ext) (hc.pull _ ptree_ext) (hb.pull _ ptree_ext) .var)
    h).mono fun a => by rw [Nat.add_comm (S a)]
theorem UProgs.cases {Z : α → Type} [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))] {f : ∀ a, Y a → X a → Z a}
    {c : ∀ a, X a → Y a} (hX : Listed e fun a => Idx (X a)) (hc : UProgs e c T)
    (h : UProgs (ext e Y) (fun p => f p.1 p.2) fun p => S p.1) :
    UProgs e (fun a x => f a (c a x) x) fun a => Fintype.card (Y a) * (S a + len (Y a) * (T a + 1)) + 1 :=
  UProg.cases (f := fun (p : Σ a, Idx (Z a)) v x => Bits.bit p.2 (f p.1 v x)) (hY.pull _ ptree_ext)
    (hI.pull _ ptree_ext) (hb.pull _ ptree_ext) (hX.pull _ ptree_ext) (hc.pull _ ptree_ext)
    (UProg.pull h (fun p : Σ p : Σ a, Idx (Z a), Y p.1 => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_ext_swap)
/-! ## Functions given by tables -/

/-- Each monomial gets a node, computed from the monomial with its first position removed; one further node
holds the sum. -/
theorem UProg.table_two_pow {f : ∀ a, Y a → F2} (hf : PTime (ext e Y) fun p => f p.1 p.2)
    (bd : PBound e fun a => 2 ^ len (Y a)) : UProg e f fun a => 2 ^ (len (Y a) + 1) := by
  classical
  have sets : Listed e fun a => Finset (Idx (Y a)) := .finset hI bd
  obtain ⟨c, hc, eq⟩ := PTime.exists_solution (e := e) (b := f)
    (v := fun a (U : Finset (Idx (Y a))) (y : Y a) => monom U (bits y)) (by unfold monom bits; ptime)
    (.lam hY hf) fun a =>
      let ⟨c, _, hc⟩ := degLE_iff.1 (DegLE.of_faithful (f a))
      ⟨c, funext fun x => by simp [hc, mul_comm]⟩
  refine (UProg.of_rank (ι := fun a => Option (Finset (Idx (Y a))))
    (rk := fun a o => o.elim (len (Y a) + 1) fun U => U.card)
    (p := fun a o => o.elim (f a) fun U y => monom U (bits y))
    (src := fun _ o _ => if o = some ∅ then 1 else 0)
    (A := fun a w o x => o.elim (w.elim 0 fun U => c a U) fun U =>
      (sorted U).head?.elim 0 fun i => if w = some (U.erase i) then bit i x else 0)
    (v := fun _ => none) (by ptime) (by ptime) (by ptime) .none ?_).mono fun a => ?_
  · rintro a (_ | U) x
    · have small (U : Finset (Idx (Y a))) : U.card ≤ len (Y a) := card_idx (α := Y a) ▸ U.card_le_univ
      simp [Finset.sum_filter, small, congrFun (eq a) x, mul_comm]
    · cases hU : (sorted U).head? with
      | none =>
        obtain rfl : U = ∅ := Finset.card_eq_zero.1 (by rw [← length_sorted, List.head?_eq_none_iff.1 hU]; rfl)
        simp [monom]
      | some i =>
        have hi : i ∈ U := mem_sorted.1 (List.mem_of_mem_head? hU)
        rw [Finset.sum_filter, Finset.sum_eq_single (some (U.erase i)) (by simp +contextual [hU]) (by simp)]
        simp [-Finset.card_erase_of_mem, hU, Finset.ne_empty_of_mem hi, Finset.card_erase_lt_of_mem hi, monom,
          bits, Finset.prod_erase_mul U _ hi]
  · have := Nat.one_le_two_pow (n := len (Y a))
    rw [Fintype.card_option, Fintype.card_finset, card_idx, pow_succ]
    omega
end

end Pke.Unif
