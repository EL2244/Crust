import MerklePuzzles.Method.FunctionCost

/-!
# Computing with the clique hypergraph

A table is a weighted graph with `k` parts of `b` vertices. The positions are its edges, with one class for each pair of
parts, and the hyperedges are its `k`-cliques. The paper permutes the vertices of each part; cyclic shifts are enough.
-/

noncomputable section
namespace MerklePuzzles

instance {k : ℕ} [h : Fact (2 ≤ k)] : Inhabited (Pair k) :=
  ⟨(⟨0, Nat.zero_lt_of_lt h.out⟩, ⟨1, h.out⟩), Nat.zero_lt_one⟩

variable [Scale] [Model] (k : ℕ)

/-- There are only constantly many pairs, so their numbering is a distinction of cases. -/
instance : Index fun _ => Pair k where
  param := inferInstanceAs (Param fun _ => Fintype.card (Pair k))
  toNumber := (Local.cases
    (fun (p : Fin k × Fin k) N (_ : Pair k) => if h : p.1 < p.2 then (number (⟨p, h⟩ : Pair k)).val else 0)
    (fun _ => .param _) Local.id.subtype_val).recode fun _ t => congrArg Words.single (dite_eq_left t.2)
  ofNumber := (Local.cases (fun i N (_ : Fin (count (Pair k))) => (number.symm i : Pair k).val)
    (fun _ => .const _) .id).recode fun _ _ => rfl

theorem Hypergraph.isLocal_clique [Fact (2 ≤ k)] (b : ℕ → ℕ) [Param b] [∀ N, NeZero (b N)] :
    Hypergraph.IsLocal fun N => Hypergraph.clique k (b N) where
  place := Local.formula (fun N (p : Pair k × (Fin k → ZMod (b N))) => (p.2 p.1.val.1, p.2 p.1.val.2)) fun _ _ => rfl
  sub_edges := by locality
  sub_places := by locality

end MerklePuzzles
