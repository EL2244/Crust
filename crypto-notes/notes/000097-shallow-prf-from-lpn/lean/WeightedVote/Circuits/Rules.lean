import WeightedVote.Circuits.Networks
import WeightedVote.Definitions.Trees
import Shared.Complexity.Math.Log2
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Calculus.MoreNumbers

/-!
# Connectives, trees and quantifiers

Connectives take constant depth. A quantifier takes constant depth with wide gates, and logarithmic depth with gates of
two arguments, where it becomes a binary tree.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset

/-! ## Binary trees -/

section Trees
variable {Y : Type} {op : Y → Y → Y} {h : ℕ}

/-- The value at the ancestor of height `l` of the leaf `v`. -/
def ancestorValue (op : Y → Y → Y) (y : Str h → Y) (l : ℕ) (v : Str h) : Y :=
  root op l fun u => y fun i => if low : i.val < l then u ⟨i, low⟩ else v i

theorem ancestorValue_succ (y : Str h → Y) (l : ℕ) (v : Str h) : ancestorValue op y (l + 1) v =
    op (ancestorValue op y l fun i => if i.val = l then 0 else v i)
      (ancestorValue op y l fun i => if i.val = l then 1 else v i) := by
  have leaf (u : Str l) (b : F2) (i : Fin h) :
      (if low : i.val < l + 1 then (Fin.snoc u b : Str (l + 1)) ⟨i, low⟩ else v i) =
        if low : i.val < l then u ⟨i, low⟩ else if i.val = l then b else v i := by
    simp only [Fin.snoc, cast_eq]
    split_ifs <;> first | rfl | omega
  simp only [ancestorValue, root, leaf]

theorem root_and (y : Str h → Prop) : root And h y ↔ ∀ v, y v := by
  induction h with
  | zero => exact ⟨fun hy v => Subsingleton.elim 0 v ▸ hy, fun hy => hy 0⟩
  | succ h ih =>
    rw [root, ih, ih, ← (Fin.snocEquiv fun _ => F2).forall_congr_right, Prod.forall]
    exact (Fin.forall_fin_two (p := fun b : F2 => ∀ v : Str h, y (Fin.snoc v b))).symm

end Trees

variable {α : Type} {e : α → Tree} {B : Basis} {ι κ X Y : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- Depth `O(d)` is enough to read one wire for each element of `κ`. With wide gates this always holds. -/
def Basis.CanRead (B : Basis) (κ : α → Type) (d : α → ℕ) : Prop :=
  B = .nc → ∃ c, ∀ a, Nat.card (κ a) ≤ 2 ^ (c * (d a + 1))

theorem Basis.CanRead.wide {d : α → ℕ} (h : B ≠ .nc := by decide) : B.CanRead X d := fun nc => (h nc).elim

theorem Basis.CanRead.pull {α' : Type} {d : α → ℕ} (h : B.CanRead X d) (φ : α' → α) :
    B.CanRead (fun a => X (φ a)) fun a => d (φ a) := fun nc => (h nc).imp fun _ few a => few (φ a)

/-- The elements of `κ` can then be placed at the leaves of a tree of height `O(d)`. -/
theorem exists_leaves [∀ a, Finite (κ a)] {d : α → ℕ} (hκ : Listed e κ) (few : Basis.nc.CanRead κ d) :
    ∃ (h : α → ℕ) (leaf : ∀ a, Str (h a) → Option (κ a)) (c : ℕ), PTime e h ∧ (PBound e fun a => 2 ^ h a) ∧
      (PTime (ext e fun a => Str (h a)) fun p => leaf p.1 p.2) ∧
      ∀ a, IsNumbering (leaf a) ∧ Nat.card (κ a) ≤ 2 ^ h a ∧ h a ≤ c * (d a + 1) := by
  obtain ⟨c, few⟩ := few rfl
  have room (a) : Nat.card (κ a) ≤ 2 ^ ((Nat.card (κ a)).log2 + 1) := Nat.lt_log2_self.le
  obtain ⟨leaf, hleaf, numbers⟩ := hκ.exists_numbering (by ptime) room
  refine ⟨_, leaf, c + 1, by ptime, (hκ.pbound_card.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2), hleaf,
    fun a => ⟨numbers a, room a, ?_⟩⟩
  have := log2_mono (few a)
  rw [Nat.log2_two_pow] at this
  rw [add_one_mul c]
  omega

namespace Shallow
variable {w : ∀ a, ι a → X a → Prop} {f g : ∀ a, X a → Prop} {d : α → ℕ}

/-! ## Connectives -/

theorem literal (i : ∀ a, ι a) {c : α → Prop} (hi : PTime e i) (hc : PDec e c) :
    Shallow e B w (fun a x => w a (i a) x ↔ c a) d := by
  classical
  refine gate (fun a => [(i a, decide ¬c a)]) (by ptime) (by simp) fun a x s hs => ?_
  by_cases h : c a <;> simp [Basis.gate, h, ← hs]

/-- A function that is one of the wires. -/
theorem wire (i : ∀ a, ι a) (hi : PTime e i := by ptime) (same : ∀ a x, f a x ↔ w a (i a) x := by exact fun _ _ => .rfl) :
    Shallow e B w f d :=
  (literal i hi (.const True)).congr fun a x => by rw [same, iff_true]

/-- A function of `φ x`, where each wire that describes `φ x` is computed from `x`. -/
theorem comp [∀ a, Finite (κ a)] {v : ∀ a, κ a → Y a → Prop} {f : ∀ a, Y a → Prop} (h : Shallow e B v f d)
    (φ : ∀ a, X a → Y a) (hκ : Listed e κ)
    (hφ : Shallow (ext e κ) B (fun p => w p.1) (fun p x => v p.1 p.2 (φ p.1 x)) fun p => d p.1) :
    Shallow e B w (fun a x => f a (φ a x)) d :=
  share (v := fun a k x => v a k (φ a x)) hκ hφ (h.rewire φ (fun _ k => .inr k) (by ptime) fun _ _ _ => .rfl)

theorem iff_const {c : α → Prop} (h : Shallow e B w f d) (hc : PDec e c) : Shallow e B w (fun a x => f a x ↔ c a) d :=
  share (κ := fun _ => Unit) (v := fun a _ => f a) (.const _) (h.pull Sigma.fst ptree_ext)
    (literal (fun _ => Sum.inr ()) (by ptime) hc)

theorem not (h : Shallow e B w f d) : Shallow e B w (fun a x => ¬f a x) d :=
  (h.iff_const (.const False)).congr fun _ _ => by rw [iff_false]

/-- Whatever depends only on the parameter is worked out by the machine that writes the circuit. -/
theorem const {c : α → Prop} (hc : PDec e c := by ptime) : Shallow e B w (fun a _ => c a) d :=
  have empty : Shallow e B w (fun _ _ => B.fires [] = true) d := gate (fun _ => []) .nil (by simp) fun _ _ _ _ => .rfl
  (empty.iff_const ((PDec.const (B.fires [] = true)).iff hc)).congr fun _ _ => by tauto

theorem and (hf : Shallow e B w f d) (hg : Shallow e B w g d) : Shallow e B w (fun a x => f a x ∧ g a x) d := by
  refine share (κ := fun _ => Unit) (v := fun a _ => f a) (.const _) (hf.pull Sigma.fst ptree_ext) ?_
  refine share (κ := fun _ => Unit) (v := fun a _ => g a) (.const _)
    ((hg.pull Sigma.fst ptree_ext).rewire (fun _ x => x) (fun _ i => .inl i) (by ptime) fun _ _ _ => .rfl) ?_
  refine gate (fun _ => [(.inl (.inr ()), false), (.inr (), false)]) (by ptime) (by simp) fun a x s hs => ?_
  have pair : ∀ p q, B.fires [p, q] = (p && q) := by cases B <;> decide
  simp [Basis.gate, pair, hs]

theorem imp (hf : Shallow e B w f d) (hg : Shallow e B w g d) : Shallow e B w (fun a x => f a x → g a x) d :=
  (hf.and hg.not).not.congr fun _ _ => by tauto

theorem ite {c : ∀ a, X a → Prop} (hc : Shallow e B w c d) (hf : Shallow e B w f d) (hg : Shallow e B w g d) :
    Shallow e B w (fun a x => (c a x → f a x) ∧ (¬c a x → g a x)) d := (hc.imp hf).and (hc.not.imp hg)

theorem eq_bit {b : ∀ a, X a → F2} {c : α → F2} (hc : PTime e c) (h : Shallow e B w (fun a x => b a x = 1) d) :
    Shallow e B w (fun a x => b a x = c a) d :=
  (h.iff_const (c := (c · = 1)) (by ptime)).congr fun _ _ => (by decide : ∀ b c : F2, b = c ↔ (b = 1 ↔ c = 1)) _ _

/-! ## Trees -/

/-- **A binary tree** of height `h` whose nodes have depth `d` has depth `h d`. A value `y` is described by the wires
`read a k y`. -/
theorem tree [∀ a, Finite (κ a)] (op : ∀ a, Y a → Y a → Y a) (read : ∀ a, κ a → Y a → Prop) {h : α → ℕ} {k : ∀ a, κ a}
    (hκ : Listed e κ) (hh : PTime e h) (small : PBound e fun a => 2 ^ h a) (hk : PTime e k)
    (node : Shallow (ext e κ) B (fun p (i : F2 × κ p.1) (y : F2 → Y p.1) => read p.1 i.2 (y i.1))
      (fun p y => read p.1 p.2 (op p.1 (y 0) (y 1))) fun p => d p.1) :
    Shallow e B (fun a (i : Str (h a) × κ a) (y : Str (h a) → Y a) => read a i.2 (y i.1))
      (fun a y => read a (k a) (root (op a) (h a) y)) fun a => h a * (d a + 1) := by
  have leaves := Listed.cube hh small
  refine (iterate (k := fun a => (fun _ => 0, k a))
    (fun a l (i : Str (h a) × κ a) y => read a i.2 (ancestorValue (op a) y l i.1)) (leaves.prod hκ) hh (by ptime) ?_).congr
    fun a y => by simp [ancestorValue]
  simp only [ancestorValue_succ]
  exact (node.pull (e' := ext e fun a => Fin (h a) × Str (h a) × κ a) (fun p => ⟨p.1, p.2.2.2⟩) (by ptree)).rewire
    (fun p y b => ancestorValue (op p.1) y p.2.1 fun i => if i.val = p.2.1.val then b else p.2.2.1 i)
    (fun p q => (fun i => if i.val = p.2.1.val then q.1 else p.2.2.1 i, q.2)) (by ptime) fun _ _ _ => .rfl

/-! ## Quantifiers -/

/-- A majority gate, padded with constants, compares the number of ones with any threshold. -/
theorem atLeast [∀ a, Fintype (κ a)] {θ : α → ℕ} {v : ∀ a, κ a → X a → Prop} [∀ a k x, Decidable (v a k x)]
    (hκ : Listed e κ) (hθ : PTime e θ) : Shallow e .tc v (fun a x => θ a ≤ #{k | v a k x}) d := by
  classical
  refine share (κ := fun _ => Unit) (v := fun _ _ _ => True) (.const _) (const (.const True)) ?_
  refine gate (fun a => (allOf (κ a)).map (fun k => (.inl k, false)) ++
    (List.replicate ((allOf (κ a)).length + 1) (.inr (), false) ++ List.replicate (2 * θ a) (.inr (), true))) (by ptime)
    (by simp) fun a x s hs => ?_
  have ones : ((allOf (κ a)).map fun k => s (.inl k)).count true = #{k | v a k x} := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_allOf.filter _)]
    exact congrArg card (by ext; simp [hs])
  simp [Basis.gate, Basis.fires, Function.comp_def, List.count_replicate, ones, (hs (.inr ())).2 trivial]
  omega

variable [∀ a, Finite (κ a)] {v : ∀ a, κ a → X a → Prop}

/-- The AND of all wires. -/
theorem all_wires (hκ : Listed e κ) (few : B.CanRead κ d) : Shallow e B v (fun a x => ∀ k, v a k x) d := by
  classical
  cases B with
  | ac =>
    exact gate (fun a => (allOf (κ a)).map fun k => (k, false)) (by ptime) (by simp) fun a x s hs => by
      simp [Basis.gate, Basis.fires, hs]
  | tc =>
    have := fun a => Fintype.ofFinite (κ a)
    refine (atLeast (θ := fun a => Fintype.card (κ a)) hκ (by ptime)).congr fun a x => ?_
    rw [(card_le_univ _).ge_iff_eq, card_eq_iff_eq_univ, eq_univ_iff_forall]
    simp
  | nc =>
    obtain ⟨h, leaf, c, hh, small, hleaf, facts⟩ := exists_leaves hκ few
    have top := tree (B := .nc) (d := fun _ => 0) (κ := fun _ => Unit) (k := fun _ => ()) (fun _ => And) (fun _ _ y => y)
      (.const _) hh small (.const _) (and (wire fun _ => (0, ())) (wire fun _ => (1, ())))
    refine ((top.mono c fun a => by simpa using (facts a).2.2).comp (fun a x u => ∀ k, leaf a u = some k → v a k x)
      ((Listed.cube hh small).prod (.const _)) ?_).congr fun a x => ?_
    · refine gate (fun p => (leaf p.1 p.2.1).elim [] fun k => [(k, false)]) (by ptime) (fun _ p => ?_) fun p x s hs => ?_
      · cases leaf p.1 p.2.1 <;> simp
      · cases is : leaf p.1 p.2.1 <;> simp [Basis.gate, Basis.fires, is, hs]
    · rw [root_and]
      exact ⟨fun all _ k _ => all k, fun all k => ((facts a).1 k).exists.elim fun u => all u k⟩

theorem all (hκ : Listed e κ) (few : B.CanRead κ d)
    (h : Shallow (ext e κ) B (fun p => w p.1) (fun p => v p.1 p.2) fun p => d p.1) :
    Shallow e B w (fun a x => ∀ k, v a k x) d :=
  (all_wires (v := v) hκ few).comp (fun _ x => x) hκ h

theorem any (hκ : Listed e κ) (few : B.CanRead κ d)
    (h : Shallow (ext e κ) B (fun p => w p.1) (fun p => v p.1 p.2) fun p => d p.1) :
    Shallow e B w (fun a x => ∃ k, v a k x) d :=
  (all (v := fun a k x => ¬v a k x) hκ few h.not).not.congr fun _ _ => by simp

end Shallow
end WeightedVote
