import FiveNGates.Drawing.Values
import Shared.Complexity.Circuit.Bool

/-!
# Every circuit can be drawn (Lemma 6.2)

We absorb the constants into the gates, drop the gates from which no path leads to the output, and give each value a
path of forks that takes it to its readers.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n s : ℕ} {f : BitString n → F2} {Gate : Type}

/-- A circuit without constants, together with the values of its nodes, which are its inputs and gates. -/
structure Program (n : ℕ) (Gate : Type) where
  reads : Gate → Bool → Fin n ⊕ Gate
  output : Fin n ⊕ Gate
  level : Fin n ⊕ Gate → ℕ
  level_lt : ∀ g i, level (reads g i) < level (.inr g)
  op : Gate → F2 → F2 → F2
  value : BitString n → Fin n ⊕ Gate → F2
  value_input : ∀ t x, value t (.inl x) = t x
  value_gate : ∀ t g, value t (.inr g) = op g (value t (reads g false)) (value t (reads g true))

/-- The value of `f` can be read off the output node. -/
def Program.Computes (P : Program n Gate) (f : BitString n → F2) : Prop :=
  ∃ read : F2 → F2, ∀ t, f t = read (P.value t P.output)

/-- A gate that reads a constant may as well read the first input and ignore it. -/
theorem exists_program (hn : 0 < n) (h : HasCirc f s) : ∃ P : Program n (Fin s), P.Computes f := by
  obtain ⟨N, run⟩ := Complexity.hasCirc_iff_run.1
    ((Complexity.HasCirc.pi_const (f := fun t (_ : Unit) => f t) fun _ => h).mono (t := s) (by simp))
  let level : Fin n ⊕ Fin s → ℕ := Sum.elim (fun _ => 0) fun g => g + 1
  have node (bound : ℕ) (v : Fin n ⊕ F2 ⊕ Fin s) : ∃ (u : Fin n ⊕ Fin s) (read : F2 → F2), level u ≤ bound ∧
      ∀ t, v.elim t (Sum.elim id fun g => if g.val < bound then N.value t g else 0) = read (u.elim t (N.value t)) := by
    rcases v with x | c | g
    · exact ⟨.inl x, id, Nat.zero_le _, fun _ => rfl⟩
    · exact ⟨.inl ⟨0, hn⟩, fun _ => c, Nat.zero_le _, fun _ => rfl⟩
    · by_cases lt : g.val < bound
      · exact ⟨.inr g, id, lt, fun _ => ite_eq_left lt⟩
      · exact ⟨.inl ⟨0, hn⟩, fun _ => 0, Nat.zero_le _, fun _ => ite_eq_right lt⟩
  choose node read le eq using node
  refine ⟨{
    reads := fun g i => node g (bif i then N.right g else N.left g)
    output := node s (N.out ())
    level := level
    level_lt := fun g i => Nat.lt_succ_of_le (le ..)
    op := fun g a b => N.op g (read g (N.left g) a) (read g (N.right g) b)
    value := fun t => Sum.elim t (N.value t)
    value_input := fun _ _ => rfl
    value_gate := fun t g => ?_ }, read s (N.out ()), fun t => ?_⟩
  · simp only [cond, ← eq]
    rw [Sum.elim_inr, Complexity.Gates.value]
    rfl
  · simp only [← eq, Fin.is_lt, ite_true]
    exact (congrFun (congrFun run t) ()).symm

namespace Program

variable (P : Program n Gate)

/-- The nodes from which a path leads to the output. -/
inductive Live : Fin n ⊕ Gate → Prop
  | output : Live P.output
  | reads {g : Gate} (i : Bool) : Live (.inr g) → Live (P.reads g i)

/-- The node is the output, or is read by a gate. -/
def IsUsed (v : Fin n ⊕ Gate) : Prop := P.output = v ∨ ∃ g i, P.reads g i = v

/-- Keep only the gates from which a path leads to the output. -/
theorem exists_pruned (h : P.Computes f) :
    ∃ Q : Program n {g // P.Live (.inr g)}, Q.Computes f ∧ ∀ g, Q.IsUsed (.inr g) := by
  let old : Fin n ⊕ {g // P.Live (.inr g)} → Fin n ⊕ Gate := Sum.map id Subtype.val
  have injective : old.Injective := Function.injective_id.sumMap Subtype.val_injective
  have onto (v : Fin n ⊕ Gate) (live : P.Live v) : ∃ u, old u = v := by
    rcases v with x | g
    exacts [⟨.inl x, rfl⟩, ⟨.inr ⟨g, live⟩, rfl⟩]
  choose new old_new using onto
  refine ⟨{
    reads := fun g i => new _ (g.2.reads i)
    output := new _ .output
    level := fun v => P.level (old v)
    level_lt := fun g i => by rw [old_new]; exact P.level_lt g i
    op := fun g => P.op g
    value := fun t v => P.value t (old v)
    value_input := P.value_input
    value_gate := fun t g => by rw [old_new, old_new]; exact P.value_gate t g }, ?_, fun g => ?_⟩
  · simpa only [Computes, old_new] using h
  · have used (v) (live : P.Live v) : P.output = v ∨ ∃ (g : {g // P.Live (.inr g)}) (i : Bool), P.reads g i = v := by
      cases live with
      | output => exact .inl rfl
      | reads i live => exact .inr ⟨⟨_, live⟩, i, rfl⟩
    simp only [IsUsed, ← injective.eq_iff, old_new]
    exact used _ g.2

end Program

/-- A node that is read in `d + 1` slots gets a path of `d` forks. Then the slots and the forks are fed one to one by
the nodes and the branches of the forks, and each gets the value of the right node. -/
theorem exists_forks {Slot Node : Type} [Fintype Slot] [Fintype Node] {r : Slot → Node} (onto : r.Surjective) :
    ∃ (Fork : Type) (_ : Fintype Fork) (node : Fork → Node) (depth : Fork → ℕ)
      (feed : Slot ⊕ Fork ≃ Node ⊕ Fork × Bool),
      (∀ p, (feed p).elim id (node ·.1) = p.elim r node) ∧
      (∀ k k' b, feed (.inr k) = .inr (k', b) → depth k' < depth k) ∧
      ∀ k, ∃ a b, a ≠ b ∧ r a = node k ∧ r b = node k := by
  have count (v : Node) : ∃ d, Nonempty ({a // r a = v} ≃ Fin (d + 1)) := by
    obtain ⟨a, ha⟩ := onto v
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff (α := {a // r a = v}).2 ⟨⟨a, ha⟩⟩).ne'
    exact ⟨d, ⟨Fintype.equivFinOfCardEq hd⟩⟩
  choose d number using count
  let slots : Slot ≃ Σ v, Fin (d v + 1) :=
    (Equiv.sigmaFiberEquiv r).symm.trans (.sigmaCongrRight fun v => (number v).some)
  let Fork := Σ v, Fin (d v)
  let trunk (v : Node) : Fin (d v + 1) → Node ⊕ Fork × Bool := Fin.cases (.inl v) fun j => .inr (⟨v, j⟩, true)
  let feed : (Σ v, Fin (d v + 1)) ⊕ Fork → Node ⊕ Fork × Bool :=
    Sum.elim (fun a => Fin.lastCases (trunk a.1 (.last _)) (fun j => .inr (⟨a.1, j⟩, false)) a.2)
      fun k => trunk k.1 k.2.castSucc
  have hit (v j) : ∃ p, feed p = trunk v j := by
    induction j using Fin.lastCases with
    | last => exact ⟨.inl ⟨v, .last _⟩, by simp [feed]⟩
    | cast j => exact ⟨.inr ⟨v, j⟩, rfl⟩
  have bijective : feed.Bijective := by
    refine (Fintype.bijective_iff_surjective_and_card feed).2 ⟨?_, ?_⟩
    · rintro (v | ⟨⟨v, j⟩, _ | _⟩)
      exacts [hit v 0, ⟨.inl ⟨v, j.castSucc⟩, by simp [feed]⟩, hit v j.succ]
    · simp [Fork, sum_add_distrib]
      omega
  have carries (v j) : (trunk v j).elim id (·.1.1) = v := by induction j using Fin.cases <;> rfl
  refine ⟨Fork, inferInstance, Sigma.fst, fun k => k.2, (slots.sumCongr (.refl _)).trans (.ofBijective feed bijective),
    ?_, ?_, fun k => ?_⟩
  · have slot (a : Σ v, Fin (d v + 1)) : (feed (.inl a)).elim id (·.1.1) = a.1 := by
      obtain ⟨v, j⟩ := a
      induction j using Fin.lastCases <;> simp [feed, carries]
    rintro (a | k)
    exacts [slot (slots a), carries k.1 k.2.castSucc]
  · have before (v j k b) : trunk v j = .inr (k, b) → k.2.val < j.val := by
      induction j using Fin.cases <;> rintro ⟨⟩
      exact Nat.lt_succ_self _
    exact fun k => before k.1 k.2.castSucc
  · let a := (number k.1).some.symm
    refine ⟨a 0, a k.2.succ, fun eq => Fin.succ_ne_zero _ (a.injective (Subtype.ext eq)).symm, (a _).2, (a _).2⟩

/-- Lay the paths of forks, and send the output and each unread input into a sink. -/
theorem Program.exists_drawing [Fintype Gate] (P : Program n Gate) (h : P.Computes f) (used : ∀ g, P.IsUsed (.inr g)) :
    ∃ (D : Drawing n) (C : Circuit D), D.size = Fintype.card Gate ∧ C.Computes f := by
  let Sink := Option {x // ¬P.IsUsed (.inl x)}
  let r : Gate × Bool ⊕ Sink → Fin n ⊕ Gate := Sum.elim (fun a => P.reads a.1 a.2) fun z => z.elim P.output (.inl ·.1)
  have onto : r.Surjective := fun v => by
    by_cases hv : P.IsUsed v
    · obtain eq | ⟨g, i, eq⟩ := hv
      exacts [⟨.inr none, eq⟩, ⟨.inl (g, i), eq⟩]
    · rcases v with x | g
      exacts [⟨.inr (some ⟨x, hv⟩), rfl⟩, (hv (used g)).elim]
  obtain ⟨Fork, _, node, depth, feed, carries, deeper, shared⟩ := exists_forks onto
  let wires : Port Gate Fork Sink ≃ Wire (Fin n) Gate Fork := Port.ofSum.symm.trans (feed.trans Wire.ofSum)
  -- The forks of a node come just after it, in the order of their path.
  have acyclic : ∃ level : Vertex (Fin n) Gate Fork Sink → ℕ, ∀ p, level (wires p).start < level p.vertex := by
    obtain ⟨B, hB⟩ := Finite.exists_le depth
    obtain ⟨L, hL⟩ := Finite.exists_le P.level
    let level : Vertex (Fin n) Gate Fork Sink → ℕ
      | .input x => (B + 2) * P.level (.inl x)
      | .gate g => (B + 2) * P.level (.inr g)
      | .fork k => (B + 2) * P.level (node k) + depth k + 1
      | .sink _ => (B + 2) * (L + 1)
    have below (a m) (lt : P.level (r a) < m) : level (Wire.ofSum (feed (.inl a))).start < (B + 2) * m := by
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (B + 2) lt)
      rw [Nat.mul_succ, ← show _ = r a from carries (.inl a)]
      rcases feed (.inl a) with (x | g) | ⟨k, b⟩ <;>
        simp [level, Wire.ofSum, Wire.start, add_assoc, Nat.lt_succ_iff, hB]
    refine ⟨level, ?_⟩
    rintro (⟨g, i⟩ | k | z)
    · exact below (.inl (g, i)) _ (P.level_lt g i)
    · change level (Wire.ofSum (feed (.inr k))).start < level (.fork k)
      have eq := carries (.inr k)
      rcases hw : feed (.inr k) with (x | g) | ⟨k', b⟩ <;> rw [hw] at eq <;>
        simp [level, Wire.ofSum, Wire.start] at eq ⊢ <;> grind
    · exact below (.inr z) _ (Nat.lt_succ_of_le (hL _))
  -- An unread input has only one slot, and so no fork.
  have unread (z : Sink) (hz : z ≠ none) : ∃ x, wires (.sink z) = .input x := by
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hz
    have only : ∀ a, r a = .inl x.1 → a = .inr (some x) := by
      rintro (a | _ | y) eq
      exacts [(x.2 (.inr ⟨_, _, eq⟩)).elim, (x.2 (.inl eq)).elim, by rw [Subtype.ext (Sum.inl.inj eq)]]
    refine ⟨x, show Wire.ofSum (feed (.inl (.inr (some x)))) = _ from ?_⟩
    have eq := carries (.inl (.inr (some x)))
    rcases hw : feed (.inl (.inr (some x))) with v | ⟨k, b⟩ <;> rw [hw] at eq
    · exact congrArg (fun v => Wire.ofSum (.inl v)) eq
    · obtain ⟨a, a', ne, ha, ha'⟩ := shared k
      exact (ne ((only a (ha.trans eq)).trans (only a' (ha'.trans eq)).symm)).elim
  let D : Drawing n := { Gate, Fork, Sink, feed := wires, acyclic, root := none, unread }
  let C : Circuit D := ⟨P.op⟩
  -- Each wire carries the value of the node that it comes from.
  let origin (w : D.Wire) : Fin n ⊕ Gate := (Wire.ofSum.symm w).elim id (node ·.1)
  have origin_feed (p) : origin (wires (Port.ofSum p)) = p.elim r node := by simpa [origin, wires, D] using carries p
  have val (t : BitString n) (w : D.Wire) : C.val t w = P.value t (origin w) := by
    induction w using D.induction with
    | input x => exact (C.val_input t x).trans (P.value_input t x).symm
    | gate g ih =>
      have arg (i) : origin (D.arg g i) = P.reads g i := origin_feed (.inl (.inl (g, i)))
      rw [C.val_gate, ih, ih, arg, arg]
      exact (P.value_gate t g).symm
    | branch k b ih => exact (C.val_branch t k b).trans (ih.trans (congrArg _ (origin_feed (.inr k))))
  obtain ⟨read, h⟩ := h
  refine ⟨D, C, rfl, read, fun t => ?_⟩
  rw [h, val, show origin D.output = P.output from origin_feed (.inl (.inr none))]

/-- A function with a circuit of at most `s` gates is computed on a drawing with at most `s` gates. -/
theorem exists_drawing (hn : 0 < n) (h : HasCirc f s) :
    ∃ (D : Drawing n) (C : Circuit D), D.size ≤ s ∧ C.Computes f := by
  obtain ⟨P, hP⟩ := exists_program hn h
  obtain ⟨Q, hQ, used⟩ := P.exists_pruned hP
  obtain ⟨D, C, size, computes⟩ := Q.exists_drawing hQ used
  exact ⟨D, C, size ▸ (Fintype.card_subtype_le _).trans (Fintype.card_fin s).le, computes⟩

end FiveNGates
