import Choiceless.Tests.Programming.Sets
/-! With the cardinality function, terms can do arithmetic: a sum is the size of a disjoint union.
The tactic `express` finds a term for a function by following its shape. -/
namespace Choiceless.Tests
open Finset HF
noncomputable section

variable {τ : Vocabulary} {V W A : Type}

def ExpressibleNat (a : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ℕ) : Prop := Expressible fun 𝔄 α => num (a 𝔄 α)

/-- Kuratowski's ordered pair. -/
def orderedPair (x y : HF A) : HF A := set {set {x, x}, set {x, y}}

theorem orderedPair_inj {x y x' y' : HF A} (h : orderedPair x y = orderedPair x' y') : x = x' ∧ y = y' := by
  have pairs (a b c d : HF A) : set {a, b} = set {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
    rw [set_inj, ← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]
  simp only [orderedPair, pairs] at h
  clear pairs
  grind

variable {a b : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ℕ} {P : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Prop}
  {s : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → Finset (HF 𝔄.Elem)}
  {φ : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ℕ → Prop}

theorem Expressible.num (h : ExpressibleNat a) : Expressible fun 𝔄 α => num (a 𝔄 α) := h

/-- The set of the numbers below `a` that satisfy `φ`. A variable stands for the number of its elements. -/
theorem ExpressibleSet.numbers {_ : ∀ 𝔄 α i, Decidable (φ 𝔄 α i)} (ha : ExpressibleNat a)
    (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none).elems.card) :
    ExpressibleSet fun 𝔄 α => ((range (a 𝔄 α)).filter (φ 𝔄 α)).image num := by
  have h : ExpressibleSet fun 𝔄 α => (num (a 𝔄 α)).elems.filter fun x => φ 𝔄 α x.elems.card := (elems ha).filter hφ
  exact h.congr fun 𝔄 α => by rw [elems_num, filter_image]; simp only [card_num]

namespace ExpressibleNat

theorem congr (h : ExpressibleNat a) (e : ∀ 𝔄 α, a 𝔄 α = b 𝔄 α) : ExpressibleNat b := funext₂ e ▸ h

theorem rename (h : ExpressibleNat a) (σ : V → W) : ExpressibleNat fun 𝔄 α => a 𝔄 fun v => α (σ v) :=
  Expressible.rename h σ

theorem card (hs : ExpressibleSet s) : ExpressibleNat fun 𝔄 α => (s 𝔄 α).card :=
  (Expressible.static .card fun _ => hs).congr fun 𝔄 α => by simp [Static.apply]

theorem size : ExpressibleNat fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => 𝔄.size :=
  (card .atoms).congr fun _ _ => card_image_of_injective _ atom_injective

theorem const (k : ℕ) : ExpressibleNat fun (𝔄 : FinStructure τ) (_ : V → HF 𝔄.Elem) => k := by
  induction k with
  | zero => exact Expressible.zero
  | succ k ih => exact ExpressibleSet.insert ih (.elems ih)

theorem ite {_ : ∀ 𝔄 α, Decidable (P 𝔄 α)} (hP : ExpressibleProp P) (ha : ExpressibleNat a) (hb : ExpressibleNat b) :
    ExpressibleNat fun 𝔄 α => if P 𝔄 α then a 𝔄 α else b 𝔄 α :=
  (Expressible.ite hP ha hb).congr fun _ _ => (apply_ite num ..).symm

theorem sum {f : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → HF 𝔄.Elem → ℕ} (hs : ExpressibleSet s)
    (hf : ExpressibleNat fun 𝔄 α => f 𝔄 (fun v => α (some v)) (α none)) :
    ExpressibleNat fun 𝔄 α => ∑ x ∈ s 𝔄 α, f 𝔄 α x := by
  have pairs : ExpressibleSet fun 𝔄 α => (s 𝔄 α).biUnion fun x => (num (f 𝔄 α x)).elems.image (orderedPair x) :=
    .biUnion hs <| .image (.elems hf) <|
      .set (.pair (.set (.pair (.var (some none)) (.var (some none)))) (.set (.pair (.var (some none)) (.var none))))
  refine (card pairs).congr fun 𝔄 α => (card_biUnion fun x _ x' _ ne => ?_).trans (sum_congr rfl fun x _ => ?_)
  · simp only [Function.onFun, disjoint_left, mem_image]
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, e⟩
    exact ne (orderedPair_inj e).1.symm
  · rw [card_image_of_injective _ fun _ _ e => (orderedPair_inj e).2, card_num]

theorem add (ha : ExpressibleNat a) (hb : ExpressibleNat b) : ExpressibleNat fun 𝔄 α => a 𝔄 α + b 𝔄 α := by
  have h : ExpressibleNat fun 𝔄 α => ∑ x ∈ ({0, 1} : Finset (HF 𝔄.Elem)), if x = 0 then a 𝔄 α else b 𝔄 α :=
    sum (.pair .zero (const 1)) (ite (.eq (.var none) .zero) (ha.rename some) (hb.rename some))
  exact h.congr (by simp)

theorem mul (ha : ExpressibleNat a) (hb : ExpressibleNat b) : ExpressibleNat fun 𝔄 α => a 𝔄 α * b 𝔄 α :=
  (sum (f := fun 𝔄 α _ => b 𝔄 α) (.elems ha) (hb.rename some)).congr (by simp)

theorem pow (ha : ExpressibleNat a) (k : ℕ) : ExpressibleNat fun 𝔄 α => a 𝔄 α ^ k := by
  induction k with
  | zero => exact const 1
  | succ k ih => exact ih.mul ha

theorem sum_finite {ι : Type} {I : Finset ι} {f : ∀ 𝔄 : FinStructure τ, (V → HF 𝔄.Elem) → ι → ℕ}
    (h : ∀ i, ExpressibleNat fun 𝔄 α => f 𝔄 α i) : ExpressibleNat fun 𝔄 α => ∑ i ∈ I, f 𝔄 α i := by
  induction I using Finset.cons_induction with
  | empty => exact const 0
  | cons i I hi ih => exact ((h i).add ih).congr fun _ _ => (sum_cons hi).symm

end ExpressibleNat

namespace ExpressibleProp

theorem nat_eq (ha : ExpressibleNat a) (hb : ExpressibleNat b) : ExpressibleProp fun 𝔄 α => a 𝔄 α = b 𝔄 α :=
  (eq ha hb).congr fun _ _ => num_inj

theorem lt (ha : ExpressibleNat a) (hb : ExpressibleNat b) : ExpressibleProp fun 𝔄 α => a 𝔄 α < b 𝔄 α :=
  (mem ha (.elems hb)).congr (by simp [mem_num])

theorem exists_lt (ha : ExpressibleNat a)
    (hφ : ExpressibleProp fun 𝔄 α => φ 𝔄 (fun v => α (some v)) (α none).elems.card) :
    ExpressibleProp fun 𝔄 α => ∃ i < a 𝔄 α, φ 𝔄 α i :=
  (exists_mem (φ := fun 𝔄 α x => φ 𝔄 α x.elems.card) (.elems ha) hφ).congr (by simp [mem_num])

/-- A congruence modulo a fixed number. -/
theorem cast_eq {p : ℕ} [NeZero p] (ha : ExpressibleNat a) (γ : ZMod p) :
    ExpressibleProp fun 𝔄 α => (a 𝔄 α : ZMod p) = γ := by
  have h : ExpressibleProp fun 𝔄 α => ∃ k < a 𝔄 α + 1, a 𝔄 α = γ.val + p * k :=
    exists_lt (ha.add (.const 1)) <|
      nat_eq (ha.rename some) (.add (.const _) (.mul (.const p) (.card (.elems (.var none)))))
  refine h.congr fun 𝔄 α => ⟨fun ⟨k, _, e⟩ => by simp [e], fun e => ⟨a 𝔄 α / p, ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Nat.div_le_self ..)
  · rw [← e, ZMod.val_natCast, Nat.mod_add_div]

end ExpressibleProp

/-- Apply the rules above, and those in brackets, for as long as possible. -/
macro "express" "[" rules:term,* "]" : tactic => `(tactic| repeat' with_reducible first
  | intro _
  | (first | fail $[| apply $rules:term]*)
  | apply Expressible.var | apply Expressible.zero | apply Expressible.set | apply Expressible.num
  | apply ExpressibleSet.atoms | apply ExpressibleSet.elems | apply ExpressibleSet.numbers
  | apply ExpressibleSet.filter | apply ExpressibleSet.image | apply ExpressibleSet.biUnion
  | apply ExpressibleSet.insert
  | apply ExpressibleNat.const | apply ExpressibleNat.size | apply ExpressibleNat.card | apply ExpressibleNat.ite
  | apply ExpressibleNat.add | apply ExpressibleNat.mul | apply ExpressibleNat.pow
  | apply ExpressibleNat.sum | apply ExpressibleNat.sum_finite
  | apply ExpressibleProp.const | apply ExpressibleProp.mem
  | apply ExpressibleProp.related₂ | apply ExpressibleProp.related
  | apply ExpressibleProp.nat_eq | apply ExpressibleProp.lt | apply ExpressibleProp.cast_eq
  | apply ExpressibleProp.not | apply ExpressibleProp.and | apply ExpressibleProp.or | apply ExpressibleProp.imp
  | apply ExpressibleProp.iff | apply ExpressibleProp.forall_mem | apply ExpressibleProp.exists_lt
  | apply ExpressibleProp.exists_tuple | apply ExpressibleProp.exists_finite | apply ExpressibleProp.forall_finite)

end
end Choiceless.Tests
