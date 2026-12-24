import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
/-! Positive heights; makers with inputs and one txid have the same inputs. Txids of other makers are free. -/
namespace TxidRuns
variable {D : Type} [DecidableEq D]
/-- txid with sort, index, date -/
abbrev Id (D : Type) := D × ℕ × ℕ
structure Tx (D : Type) where
  (h : ℕ) (txid : D) (ins : List (Id D)) (n : ℕ)
def Tx.made (x : Tx D) : List (Id D) := (List.range x.n).map fun i => (x.txid, i, if x.ins = [] then x.h else 0)
/-- Makers, newest first, and V's set of unspent ids, from the empty set. -/
inductive Run : List (Tx D) → List (Id D) → Prop
  | nil : Run [] []
  | cons {l U} (x : Tx D) : Run l U → x.ins.Nodup → (∀ i ∈ x.ins, i ∈ U) → (∀ i ∈ x.made, ∀ y ∈ l, y.h = x.h → i ∉ y.made) →
      Run (x :: l) (x.made ++ U.filter (· ∉ x.ins))
theorem once {l : List (Tx D)} {U} (r : Run l U) (pos : ∀ x ∈ l, 0 < x.h)
    (one : ∀ x ∈ l, ∀ y ∈ l, x.ins ≠ [] → y.ins ≠ [] → x.txid = y.txid → x.ins = y.ins) :
    (l.flatMap (·.made)).Nodup ∧ (l.flatMap (·.ins)).Nodup ∧ (∀ i ∈ l.flatMap (·.ins), i ∈ l.flatMap (·.made)) ∧
      ∀ i, i ∈ U ↔ i ∈ l.flatMap (·.made) ∧ i ∉ l.flatMap (·.ins) := by
  induction r with
  | nil => simp
  | @cons l U x _ nd un nw ih =>
    obtain ⟨a, b, c, d⟩ := ih (fun x m => pos x (.tail _ m)) fun x m y m' => one x (.tail _ m) y (.tail _ m')
    have new : ∀ i ∈ x.made, i ∉ l.flatMap (·.made) := fun i m m' => by
      obtain ⟨y, my, m'⟩ := List.mem_flatMap.mp m'
      obtain ⟨j, -, e⟩ := List.mem_map.mp m
      obtain ⟨k, -, e'⟩ := List.mem_map.mp m'
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.trans e'.symm)
      have e3 := (Prod.mk.inj e2).2
      have p1 := pos x (.head _)
      have p2 := pos y (.tail _ my)
      by_cases z : x.ins = [] <;> by_cases z' : y.ins = [] <;> simp only [z, z', ite_true, ite_false] at e3
      · exact nw i m y my e3.symm m'
      · omega
      · omega
      · obtain ⟨w, mw⟩ := List.exists_mem_of_ne_nil _ z
        exact ((d w).1 (un w mw)).2 (List.mem_flatMap.mpr ⟨y, my, one x (.head _) y (.tail _ my) z z' e1 ▸ mw⟩)
    simp only [List.flatMap_cons, List.nodup_append, List.mem_append, List.mem_filter, decide_eq_true_eq]
    refine ⟨⟨List.nodup_range.map fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1, a, fun i m j m' e => new i m (e ▸ m')⟩,
      ⟨nd, b, fun i m j m' e => ((d i).1 (un i m)).2 (e ▸ m')⟩, fun i m => .inr (m.elim (fun m => ((d i).1 (un i m)).1) (c i)), fun i => ?_⟩
    have := d i; have := new i; have := c i; have := fun m => ((d i).1 (un i m)).1
    grind
end TxidRuns
#print axioms TxidRuns.once
