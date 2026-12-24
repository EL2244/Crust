import Shared.Complexity.Circuit.Gates
import Shared.Complexity.PolyTime.Bits.Space

/-! Gate lists computed in polynomial time. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {ι κ : α → Type} [∀ a, Coded (ι a)]
  [∀ a, Coded (κ a)] {s : α → ℕ}

/-- The gate count, every gate and every output wire are computed in polynomial time. -/
structure UGates (e : α → Tree) (C : ∀ a, Gates (ι a) (κ a) (s a)) : Prop where
  size : PTime e s
  op : PTime (ext e fun a => Fin (s a)) fun p => (C p.1).op p.2
  left : PTime (ext e fun a => Fin (s a)) fun p => (C p.1).left p.2
  right : PTime (ext e fun a => Fin (s a)) fun p => (C p.1).right p.2
  out : PTime (ext e κ) fun p => (C p.1).out p.2

variable {C : ∀ a, Gates (ι a) (κ a) (s a)}

theorem UGates.pull (h : UGates e C) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UGates e' fun a => C (φ a) :=
  ⟨h.size.pull φ hφ, h.op.pull _ (hφ.ext_map _), h.left.pull _ (hφ.ext_map _), h.right.pull _ (hφ.ext_map _),
    h.out.pull _ (hφ.ext_map _)⟩

theorem UGates.rename {ι' : α → Type} [∀ a, Coded (ι' a)] (h : UGates e C) {φ : ∀ a, ι a → ι' a}
    (hφ : PTime (ext e ι) fun p => φ p.1 p.2) : UGates e fun a => (C a).rename (φ a) id := by
  obtain ⟨size, op, left, right, out⟩ := h
  refine ⟨size, op, ?_, ?_, ?_⟩ <;> simp only [Gates.rename, Sum.map, Function.comp_def, id] <;> ptime

variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]

theorem UGates.run (h : UGates e C) (hκ : Listed e κ) :
    PTime (ext e fun a => ι a → F2) fun p => (C p.1).run p.2 := by
  obtain ⟨size, op, left, right, out⟩ := h
  have rounds : PTime (ext e fun a => ι a → F2) fun p => (fun w g => (C p.1).op g
      (Gates.read p.2 w g ((C p.1).left g)) (Gates.read p.2 w g ((C p.1).right g)))^[s p.1] fun _ => 0 := by
    unfold Gates.read
    ptime
  have value : PTime (ext e fun a => ι a → F2) fun p => (C p.1).value p.2 :=
    rounds.congr fun p => funext fun g => ((C p.1).iterate_eq_value p.2 _ _ g g.2).symm
  unfold Gates.run
  ptime

/-- Any family of gate lists is uniform relative to its own description, and this description is small. -/
theorem exists_uGates (C : ∀ a, Gates (ι a) (κ a) (s a)) (hι : Listed e ι) (hκ : Listed e κ) (hs : PBound e s) :
    ∃ e' : α → Tree, (PBound e fun a => (e' a).size) ∧ UGates e' C := by
  let data (a) := (s a, (C a).op, (C a).left, (C a).right, (C a).out)
  have known : PTime (fun a => enc (data a)) data := PTree.self
  refine ⟨_, ?_, known.fst, known.snd.fst.unlam, known.snd.snd.fst.unlam, known.snd.snd.snd.fst.unlam,
    known.snd.snd.snd.snd.unlam⟩
  -- relative to the parameters and the gate count taken together, the tables are small
  let code (a) : Tree := .node (e a) (enc (s a))
  have size : PTime code s := PTree.self.snd
  have hι' : Listed code ι := hι.pull id PTree.self.fst
  have hκ' : Listed code κ := hκ.pull id PTree.self.fst
  have small : PSize code data := size.size.pair (Bounded.psize (by ptime) _)
  exact PBound.pull_of_size small id ((PBound.size.add hs.size_enc_nat).add (.const 1))

end Complexity
