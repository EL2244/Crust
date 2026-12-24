import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.Classes.Witness

/-! A witness may be taken to have a fixed length, and in NP it may be checked by a circuit. -/

noncomputable section

namespace Complexity

variable {α : Type} {e : α → Tree} {p : α → Prop} {C : Set Lang}

/-- What follows the first 1 of a string. -/
private def afterFirstOne (l : List Bool) : List Bool := l.drop (l.idxOf true + 1)

private theorem exists_afterFirstOne {w : List Bool} {b : ℕ} (h : w.length ≤ b) :
    ∃ y : Fin (b + 1) → Bool, afterFirstOne (List.ofFn y) = w := by
  have strip (k) : afterFirstOne (List.replicate k false ++ true :: w) = w := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [afterFirstOne, List.replicate_succ, List.idxOf_cons] using ih
  have tuple (l : List Bool) (n) (hn : l.length = n) : ∃ y : Fin n → Bool, List.ofFn y = l := hn ▸ ⟨l.get, List.ofFn_get l⟩
  obtain ⟨y, hy⟩ := tuple (List.replicate (b - w.length) false ++ true :: w) (b + 1) (by simp; omega)
  exact ⟨y, hy ▸ strip _⟩

/-- The witnesses may all have the same length. -/
theorem PIn.tuple_verifier [Robust C] (h : PIn e p (withWitness C)) : ∃ (n : α → ℕ) (q : ∀ a, (Fin (n a) → Bool) → Prop),
    PTime e n ∧ PIn (ext e fun a => Fin (n a) → Bool) (fun x => q x.1 x.2) C ∧ ∀ a, p a ↔ ∃ y, q a y := by
  obtain ⟨q, b, hq, hb, short, spec⟩ := h.verifier
  have strip : PTime (ext e fun a => Fin (b a + 1) → Bool) fun x => afterFirstOne (List.ofFn x.2) := by
    unfold afterFirstOne
    ptime
  refine ⟨fun a => b a + 1, fun a y => q a (afterFirstOne (List.ofFn y)), hb.succ,
    hq.pull (fun x : Σ a, Fin (b a + 1) → Bool => ⟨x.1, afterFirstOne (List.ofFn x.2)⟩) (ptree_ext.node strip),
    fun a => (spec a).trans ⟨fun ⟨w, hw⟩ => ?_, fun ⟨_, hy⟩ => ⟨_, hy⟩⟩⟩
  obtain ⟨y, rfl⟩ := exists_afterFirstOne (short a w hw)
  exact ⟨y, hw⟩

/-- A predicate in NP says that a circuit, which can be written down in polynomial time, accepts some input. -/
theorem PIn.exists_netlist (h : PIn e p NP) : ∃ (n : α → ℕ) (N : ∀ a, Netlist (Fin (n a)) Unit),
    PTime e n ∧ PTime e N ∧ ∀ a, p a ↔ ∃ x, (N a).run x () = 1 := by
  classical
  obtain ⟨n, q, hn, hq, spec⟩ := PIn.tuple_verifier (C := P) h
  have test := pIn_P.1 hq
  obtain ⟨N, hN, run⟩ := PTime.exists_netlist (e := e) (ι := fun a => Fin (n a)) (κ := fun _ => Unit)
    (f := fun a x _ => if q a fun i => F2.toBool (x i) then 1 else 0) (by ptime)
  refine ⟨n, N, hn, hN, fun a => (spec a).trans ⟨fun ⟨y, hy⟩ => ⟨fun i => F2.ofBool (y i), by simpa [run] using hy⟩,
    fun ⟨x, hx⟩ => ⟨fun i => F2.toBool (x i), by simpa [run] using hx⟩⟩⟩

end Complexity
