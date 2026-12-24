import MonotoneMatching.Graph.Explicit
import MonotoneMatching.LogSpace.Machines
import MonotoneMatching.LogSpace.Torus

/-!
# The graph is computable in logarithmic space

To decide whether two vertices are adjacent, look up their kinds in a finite table. The table says that they are not adjacent,
or it gives a word that must lead from the point of one to the point of the other. Following a fixed word takes a few arithmetic
operations.
-/

namespace MonotoneMatching

namespace Blueprint
variable (B : Blueprint)

/-- The entry of the table for the kinds `a` and `b`. -/
theorem exists_rule (a b : B.Kind) : ∃ (joined : Prop) (word : List Generator), ∀ q (p p' : Torus q),
    (((p, a.1), a.2), ((p', b.1), b.2)) ∈ split (B.perms q) Set.univ ↔ walk q word p = p' ∧ joined := by
  rcases a with ⟨t, c | l⟩ <;> rcases b with ⟨t', c' | l'⟩
  · exact ⟨c = c' ∧ B.shuffle c t = t', B.word c, fun q p p' => by simpa [split, perms] using and_left_comm⟩
  · exact ⟨t = t' ∧ (c = l'.castSucc ∨ c = l'.succ), [], fun q p p' => by simp [split, and_assoc]⟩
  · exact ⟨t = t' ∧ (c' = l.castSucc ∨ c' = l.succ), [], fun q p p' => by simp [split, and_assoc]⟩
  · exact ⟨False, [], fun q p p' => by simp [split]⟩

/-- Whether two vertices of `Γ n` are adjacent is decided in logarithmic space. -/
theorem logAdjacency_graph : LogAdjacency B.graph := by
  refine ⟨fun n => NumberedAdj (split (B.perms (B.side n)) Set.univ) (B.kinds * B.side n * B.side n) (B.vertex (B.side n)),
    fun _ _ _ => .rfl, fun k n u w hn hu hw => ?_⟩
  have side : LogFun k fun e => B.side (n e) :=
    .congr (f := fun e => (n e / B.kinds).sqrt - 1 + 1) (by logspace) fun e => by rw [side]; omega
  have point {u} (hu : LogFun k u) : LogPoint k fun e => B.point (B.side (n e)) (u e) :=
    ⟨fun e => u e / B.kinds, fun e => u e / B.kinds / B.side (n e), by logspace, by logspace, fun _ => rfl⟩
  have kind {u} (hu : LogFun k u) (a : B.Kind) : LogPred k fun e => B.kind (u e) = a :=
    .congr (p := fun e => u e % B.kinds = Fintype.equivFin _ a) (by logspace) fun _ =>
      (Equiv.symm_apply_eq _).trans Fin.ext_iff
  have adjacent : LogPred k fun e =>
      (B.vertex (B.side (n e)) (u e), B.vertex (B.side (n e)) (w e)) ∈ split (B.perms (B.side (n e))) Set.univ := by
    choose joined word rule using B.exists_rule
    have byTable := LogPred.exists_finite fun a => (kind hu a).and <| .exists_finite fun b => (kind hw b).and <|
      (((point hu).walk side (word a b)).eq side (point hw)).and (.const (joined a b))
    exact byTable.congr fun e => by simp only [vertex, rule, exists_eq_left']
  unfold NumberedAdj
  logspace

end Blueprint

end MonotoneMatching
