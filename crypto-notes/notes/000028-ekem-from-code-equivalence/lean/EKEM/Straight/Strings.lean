import EKEM.Straight.Tables
import EKEM.Background.Strings

/-! # Strings in a straight line

Cutting and joining strings of fixed lengths is free. -/

noncomputable section
namespace EKEM
open Complexity

variable {α β ι : Type} [Bits α] [Bits β] {f g : α → List Bool} {a b s t u : ℕ}

@[fun_prop] theorem isProj_padded_ofFn {v : α → Fin a → Bool} (h : IsProj v) (i : ℕ) :
    IsProj fun x => padded (.ofFn (v x)) i := by
  simp only [padded_ofFn]
  split_ifs
  exacts [(IsProj.apply _).comp h, .const _]

theorem Straight.ofFn {v : α → Fin a → Bool} (h : Straight v t) : StraightString (fun x => .ofFn (v x)) a t :=
  ⟨v, h, fun _ => rfl⟩

theorem Straight.first {v : α → ℕ → Bool} (h : Straight (fun x (i : Fin a) => v x i) t) :
    StraightString (fun x => first a (v x)) a t :=
  ⟨_, h, fun _ => first_eq_ofFn.symm⟩

namespace StraightString

theorem length (h : StraightString f a t) (x : α) : (f x).length = a := by
  obtain ⟨v, -, eq⟩ := h
  rw [← eq, List.length_ofFn]

theorem mono (h : StraightString f a s) (le : s ≤ t) : StraightString f a t :=
  let ⟨v, hv, eq⟩ := h
  ⟨v, hv.mono le, eq⟩

theorem cast (h : StraightString f a s) (eq : a = b) (le : s ≤ t) : StraightString f b t := eq ▸ h.mono le

theorem congr (h : StraightString f a t) (eq : ∀ x, f x = g x) : StraightString g a t := funext eq ▸ h

theorem const (x : List Bool) : StraightString (fun _ : α => x) x.length 0 :=
  ⟨fun _ => x.get, .const _, fun _ => List.ofFn_get x⟩

theorem comp {g : β → List Bool} {f : α → β} (hg : StraightString g a t) (hf : Straight f s) :
    StraightString (fun x => g (f x)) a (s + t) :=
  let ⟨_, hv, eq⟩ := hg
  ⟨_, hv.comp hf, fun _ => eq _⟩

/-- The bits of the string at any fixed places. -/
theorem read [Finite ι] (h : StraightString f a t) (place : ι → ℕ) :
    Straight (fun x i => padded (f x) (place i)) t := by
  obtain ⟨v, hv, eq⟩ := h
  exact (hv.then_free (fun v i => padded (.ofFn v) (place i)) (.pi fun _ => isProj_padded_ofFn .id _)).congr
    fun x => by rw [eq]

/-- The string as a vector of bits. -/
theorem bits (h : StraightString f a t) : Straight (fun x (i : Fin a) => padded (f x) i) t := h.read _

/-- A string made of bits of this one. -/
theorem first (h : StraightString f a t) (b : ℕ) (place : ℕ → ℕ := id) :
    StraightString (fun x => first b fun i => padded (f x) (place i)) b t :=
  (h.read fun i : Fin b => place i).first

theorem take (h : StraightString f a t) (b : ℕ) : StraightString (fun x => (f x).take b) (min b a) t :=
  (h.first (min b a)).congr fun x => take_first.symm.trans (congrArg _ (first_padded (h.length x)))

theorem drop (h : StraightString f a t) (b : ℕ) : StraightString (fun x => (f x).drop b) (a - b) t :=
  (h.first (a - b) (b + ·)).congr fun x => drop_first.symm.trans (congrArg _ (first_padded (h.length x)))

theorem append (hf : StraightString f a s) (hg : StraightString g b t) :
    StraightString (fun x => f x ++ g x) (a + b) (s + t) := by
  obtain ⟨v, hv, eq⟩ := hf
  obtain ⟨v', hv', eq'⟩ := hg
  refine ⟨_, (hv.pair hv').then_free fun p => Fin.append p.1 p.2, fun x => ?_⟩
  rw [List.ofFn_fin_append, eq, eq']

theorem flatMap {f : α → ι → List Bool} (l : List ι) (h : ∀ i ∈ l, StraightString (f · i) a t) :
    StraightString (fun x => l.flatMap (f x)) (l.length * a) (l.length * t) := by
  induction l with
  | nil => exact (const []).cast (by simp) (by simp)
  | cons i l ih =>
    exact ((h i (by simp)).append (ih fun j hj => h j (by simp [hj]))).cast (by simp [add_mul, add_comm])
      (by simp [add_mul, add_comm])

theorem eq (hf : StraightString f a s) (hg : StraightString g b t) :
    Straight (fun x => f x = g x) (s + t + 14 * b) := by
  obtain rfl | ne := eq_or_ne a b
  · obtain ⟨v, hv, eq⟩ := hf
    obtain ⟨v', hv', eq'⟩ := hg
    exact ((hv.eq hv').congr fun x => by rw [← eq, ← eq', List.ofFn_inj]).mono (by simp)
  · refine ((Straight.const False).congr fun x => (eq_false fun h => ne ?_).symm).mono (Nat.zero_le _)
    rw [← hf.length x, h, hg.length]

end StraightString

/-! ## Numbers are already stored in binary -/

theorem bit_testBit (j : Idx Bool) (x i : ℕ) : bit j (x.testBit i) = ((x / 2 ^ i : ℕ) : F2) := by
  rw [bit_bool, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

theorem isProj_testBit {val : α → ℕ} {m : ℕ} (lt : ∀ x, val x < m)
    (digit : ∀ i < Nat.clog 2 m, (fun x => ((val x / 2 ^ i : ℕ) : F2)) ∈ inputs α) (i : ℕ) :
    IsProj fun x => (val x).testBit i := by
  by_cases h : i < Nat.clog 2 m
  · exact fun j => by simpa only [bit_testBit] using digit i h
  · have le := (Nat.le_pow_clog one_lt_two m).trans (Nat.pow_le_pow_right two_pos (not_lt.1 h))
    simpa only [fun x => Nat.testBit_lt_two_pow ((lt x).trans_le le)] using IsProj.const false

theorem Straight.binary_fin {m : ℕ} {i : α → Fin m} (h : Straight i t) (a : ℕ) :
    StraightString (fun x => binary a (i x)) a t :=
  Straight.first <| h.then_free (fun i (j : Fin a) => i.val.testBit j) <| .pi fun _ =>
    isProj_testBit Fin.isLt (fun j lt => bit_mem_inputs (α := Fin m) (Fin.mk j lt)) _

end EKEM
