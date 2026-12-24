import SizeDepth.Alternating.Walk
import Shared.Complexity.Timed.Rules

/-! The descriptor of a uniform formula gives the referee all that it needs, so uniform formulas are evaluated in alternating
time proportional to their cost. -/

noncomputable section

namespace SizeDepth

open Complexity Timed

variable {Ω ν : Type} {e : Ω → Tree} {F : Ω → Expr ν (Binary ℕ)}

/-- A constant factor in the cost of a node is a constant factor in the cost of a formula. -/
theorem Expr.cost_le_mul {ι : Type} (E : Expr ν ι) {s s' c : ℕ} (pos : 0 < c) (le : s ≤ c * s') :
    E.cost s ≤ c * E.cost s' := by
  induction E with simp only [cost, Nat.mul_add, ← Nat.mul_max_mul_left]
  | sum _ k => have := Nat.le_mul_of_pos_left k pos; omega
  | _ => omega

variable [Coded ν]

/-- The number is read off the label. -/
theorem btime_number (h : PTime e fun ω => (F ω).label) : BTime e fun ω => (F ω).number := by
  have parts : PTime (ext e fun _ => Op ν) fun p => p.2.parts := PTime.var (ι := fun _ => Op ν)
  refine (PTime.sumElim (f := fun _ i => i) (g := fun _ o => o.parts.2.2) h .var parts.snd.snd).congr fun ω => ?_
  dsimp only
  rcases F ω with (_ | _) | _ | _ | _ | _ | _ <;> rfl

variable [Fintype ν] [DecidableEq ν]

/-- So is the kind. -/
theorem pdec_kind (h : PTime e fun ω => (F ω).label) (kind : NodeKind ν) : PDec e fun ω => (F ω).kind = kind := by
  let tag (E : Expr ν (Binary ℕ)) := E.label.elim (fun _ => none) fun o => some (o.parts.1, o.parts.2.1)
  let expected : NodeKind ν → Option (Fin 6 × Option ν)
    | .const b => some (cond b 1 0, none)
    | .read n => n.map fun n => (2, some n)
    | .add => some (3, none)
    | .mul => some (4, none)
    | .sum n => some (5, some n)
  have parts : PTime (ext e fun _ => Op ν) fun p => p.2.parts := PTime.var (ι := fun _ => Op ν)
  have : PTime e fun ω => tag (F ω) := .sumElim h .none (parts.fst.pair parts.snd.fst).some
  refine (PDec.eq this (.const (expected kind))).congr fun ω => ?_
  rcases F ω with (_ | _) | _ | _ | _ | _ | _ <;> rcases kind with (_ | _) | (_ | _) | _ | _ | _ <;>
    simp [tag, expected, Expr.kind, Expr.label, Op.parts]

/-- The machines of a descriptor, with one bound on all their running times. -/
theorem Descriptor.exists_navigator (d : Descriptor e F) : ∃ (N : Navigator ν (Σ ω, d.Node ω)) (k : ℕ),
    (∀ ω, N.expr ⟨ω, d.root ω⟩ = F ω) ∧ (∀ p, N.time p = ((e p.1).size + 1) ^ k) ∧
    InTime (fun ω => (e ω).word) (fun ω => N.name ⟨ω, d.root ω⟩) fun ω => ((e ω).size + 1) ^ k := by
  have short : PBound (fun p : Σ ω, d.Node ω => e p.1) fun p => (ext e d.Node p).size :=
    let ⟨_, hb, le⟩ := d.short
    (((PBound.size.add hb).add (.const 1)).pull Sigma.fst .self).of_le fun p =>
      Nat.succ_le_succ (Nat.add_le_add_left (le p.1 p.2) _)
  obtain ⟨digits, hdigits, value⟩ := (btime_number d.ptime_label).exists_digits
  obtain ⟨k₁, name⟩ := PTime.inTime (y := fun p => (ext e d.Node p).word) PTree.self.word short
  obtain ⟨k₂, number⟩ := hdigits.inTime short
  obtain ⟨k₃, kind⟩ := PTime.inTime_all
    (y := fun kind (p : Σ ω, d.Node ω) => [decide ((d.expr p.1 p.2).kind = kind)])
    (fun kind => (PTime.decide (pdec_kind d.ptime_label kind)).cons .nil) short
  have hchild (side : Bool) :
      PTime (ext e d.Node) fun p : Σ ω, d.Node ω => (ext e d.Node ⟨p.1, d.child p.1 p.2 side⟩).word :=
    PTree.word (PTree.node (ptree_ext (e := e) (ι := d.Node)) (d.ptime_child side))
  have hroot : PTime e fun ω => (ext e d.Node ⟨ω, d.root ω⟩).word := PTree.word d.ptime_root.ptree_ext
  obtain ⟨k₄, child⟩ := PTime.inTime_all hchild short
  obtain ⟨k₅, root⟩ := hroot.inTime (PBound.size (e := e))
  obtain ⟨k, le₁, le₂, le₃, le₄, le₅⟩ : ∃ k, k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k ∧ k₄ ≤ k ∧ k₅ ≤ k := ⟨k₁ + k₂ + k₃ + k₄ + k₅, by omega⟩
  let N : Navigator ν (Σ ω, d.Node ω) :=
    { expr := fun p => d.expr p.1 p.2
      child := fun p side => ⟨p.1, d.child p.1 p.2 side⟩
      name := fun p => (ext e d.Node p).word
      digits := digits
      time := fun p => ((e p.1).size + 1) ^ k
      expr_child := fun p => d.expr_child p.1 p.2
      time_child := fun _ _ => rfl
      ofDigits_digits := value
      length_name := (name k le₁).2
      length_digits := (number k le₂).2
      findDigits := (number k le₂).1
      testKind := fun j => (kind k le₃ j).1
      findChild := fun side => (child k le₄ side).1 }
  exact ⟨N, k, d.expr_root, fun _ => rfl, (root k le₅).1⟩

/-- **An alternating machine evaluates a uniform formula by walking down one path.** It needs the time to compute the data
`e` that select the formula, the time to reach one bit of the input, and the cost of the path. -/
theorem Uniform.game (h : Uniform e F) : ∃ a : ℕ, ∀ (L : Lang) (ω : List Bool → Ω) (T : ℕ → ℕ),
    (∀ x, (F (ω x)).Decides (bitAt x) (x ∈ L)) →
    InTime (fun x => x) (fun x => (e (ω x)).word) (fun x => T x.length) →
    BigO (fun x => x.length + (e (ω x)).size ^ a + (F (ω x)).cost ((e (ω x)).size ^ a)) (fun x => T x.length) →
    L ∈ ATIME T := by
  obtain ⟨d⟩ := h
  obtain ⟨N, a, expr, time, findRoot⟩ := d.exists_navigator
  refine ⟨a, fun L ω T decides data bound => ?_⟩
  -- The referee's work at one node is less than `c * u x`.
  let u (x : List Bool) : ℕ := (e (ω x)).size ^ a
  obtain ⟨c, pos, work⟩ : ∃ c > 0, ∀ x,
      Fintype.card (NodeKind ν) * (((e (ω x)).size + 1) ^ a + 6) + ((e (ω x)).size + 1) ^ a < c * u x := by
    refine ⟨(7 * Fintype.card (NodeKind ν) + 2) * 2 ^ a, by positivity, fun x => ?_⟩
    have one : 1 ≤ ((e (ω x)).size + 1) ^ a := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [Nat.mul_assoc]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ ((e (ω x)).size_succ_pow_le a))
    nlinarith [Nat.mul_le_mul_left (Fintype.card (NodeKind ν)) one]
  refine Play.mem_ATIME (code := Game.referee N (.assign (data.comp (findRoot.pull ω)) (.table none) .node))
    (D := fun x => T x.length + 30 * (c * (x.length + u x + (F (ω x)).cost (u x))) + 4) .start (.table none) (fun x => ?_)
    ((BigO.rfl.add ((bound.const_mul c).const_mul 30)).add (.const 4))
  let τ : Option ν → List Bool := Function.update (fun _ => []) none x
  have start : initial (.table none) x = Game.store [] [] τ := by
    funext k; cases k <;> simp [initial, Game.store, τ, Function.update_apply]
  have size : Game.size τ = x.length := by simpa [Game.size, τ] using Game.size_update x (fun _ : Option ν => []) none
  have claim : (x ∈ L) = (Game.value τ (F (ω x)) = ofBit true) := propext (decides x (τ ∘ some)).symm
  rw [start, claim]
  refine .run <| .assign x (by simp [Game.store, τ]) <| .goto ?_
  rw [Game.update_node]
  refine Game.decides_visit (s := c * u x) _ (expr _) (by rw [time]; exact work x) ?_
  have := work x
  have := (F (ω x)).cost_le_mul (s' := u x) pos le_rfl
  have := Nat.le_mul_of_pos_left x.length pos
  simp only [Nat.mul_add c, size, Game.store, List.length_nil]
  omega

end SizeDepth
