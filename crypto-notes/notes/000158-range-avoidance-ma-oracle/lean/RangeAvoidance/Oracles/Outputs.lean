import RangeAvoidance.Oracles.Compile

/-!
# Oracle circuits with many outputs

The circuits for the bits of the output are put one after another, with their wires renumbered.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Compile

variable {A : Lang}

/-- The new number of a wire, when `k` other wires are put after the `N` inputs. -/
def moved (N k j : ℕ) : ℕ := if j < N then j else j + k

/-- The gate, with its wires renumbered. -/
def move (N k : ℕ) (g : OracleGate) : OracleGate :=
  g.elim (fun t => .inl (t.1, moved N k t.2.1, moved N k t.2.2)) fun l => .inr (l.map (moved N k))

theorem getD_moved (x junk t : List F2) (j : ℕ) :
    (x ++ junk ++ t).getD (moved x.length junk.length j) 0 = (x ++ t).getD j 0 := by
  unfold moved
  split
  · next lt => rw [List.append_assoc, List.getD_append _ _ _ _ lt, List.getD_append _ _ _ _ lt]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
    exact congrArg (t.getD · 0) (by simp; omega)

theorem exec_move (gates : List OracleGate) (x junk t : List F2) : ∃ t' : List F2, t'.length = t.length + gates.length ∧
    exec A gates (x ++ t) = x ++ t' ∧ exec A (gates.map (move x.length junk.length)) (x ++ junk ++ t) = x ++ junk ++ t' := by
  induction gates generalizing t with
  | nil => exact ⟨t, rfl, rfl, rfl⟩
  | cons g gates ih =>
    have same : (move x.length junk.length g).value A (x ++ junk ++ t) = g.value A (x ++ t) := by
      rcases g with ⟨op, i, j⟩ | l
      · simp only [move, Sum.elim_inl, OracleGate.value, getD_moved]
      · simp only [move, Sum.elim_inr, OracleGate.value, List.map_map, Function.comp_def, getD_moved]
    obtain ⟨t', length, old, new⟩ := ih (t ++ [g.value A (x ++ t)])
    refine ⟨t', by simp [length]; omega, ?_, ?_⟩
    · rw [← old, ← List.append_assoc]; rfl
    · rw [← new, ← List.append_assoc, ← same]; rfl

/-- A gate that repeats a wire. -/
def copy (j : ℕ) : OracleGate := .inl (fun a _ => a, j, 0)

section
variable (N : ℕ) (gates : ℕ → List OracleGate) (out : ℕ → ℕ)

/-- The number of gates before the circuit number `j`. -/
def before (j : ℕ) : ℕ := ((List.range j).map fun i => (gates i).length + 1).sum

/-- The first `j` circuits on the same inputs, each followed by a copy of its output. -/
def together (j : ℕ) : List OracleGate :=
  (List.range j).flatMap fun i => (gates i ++ [copy (out i)]).map (move N (before gates i))

theorem exec_together (x : List F2) (j : ℕ) : ∃ junk : List F2, junk.length = before gates j ∧
    exec A (together x.length gates out j) x = x ++ junk ∧
      ∀ i < j, (x ++ junk).getD (x.length + before gates i + (gates i).length) 0 = (exec A (gates i) x).getD (out i) 0 := by
  induction j with
  | zero => exact ⟨[], rfl, by simp [together, exec], nofun⟩
  | succ j ih =>
    obtain ⟨junk, length, eq, right⟩ := ih
    have grows {i k : ℕ} (lt : i < k) : before gates i + (gates i).length < before gates k := by
      induction lt with
      | refl => simp [before, List.range_succ]
      | step _ ih => simp only [before, List.range_succ, List.map_append, List.sum_append] at ih ⊢; omega
    obtain ⟨t, len, old, new⟩ := exec_move (A := A) (gates j ++ [copy (out j)]) x junk []
    obtain ⟨s, len', old', -⟩ := exec_move (A := A) (gates j) x junk []
    simp only [List.append_nil] at old new old'
    obtain rfl : s ++ [(x ++ s).getD (out j) 0] = t := by
      rw [exec_append, old'] at old
      exact List.append_cancel_left ((List.append_assoc ..).symm.trans old)
    refine ⟨junk ++ (s ++ [(x ++ s).getD (out j) 0]), by simp [before, List.range_succ, length, len'], ?_, fun i hi => ?_⟩
    · rw [together, List.range_succ, List.flatMap_append, List.flatMap_singleton, exec_append, ← together, eq, ← length, new,
        List.append_assoc]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
      · rw [← List.append_assoc, List.getD_append _ _ _ _ (by have := grows lt; simp; omega), right i lt]
      · rw [old', ← List.append_assoc, ← List.append_assoc, List.getD_append_right _ _ _ _ (by simp at len' ⊢; omega)]
        simp at len'
        simp [length, len', Nat.add_assoc]

end

theorem ptime_move {α : Type} {e : α → Tree} {N k : α → ℕ} {g : α → OracleGate} (hN : PTime e N) (hk : PTime e k)
    (hg : PTime e g) : PTime e fun a => move (N a) (k a) (g a) := by
  unfold move moved
  ptime

end Compile

open Compile in
/-- A function that can be evaluated with an oracle is computed by an instance with oracle gates, the same for all oracles. -/
theorem Evaluates.exists_instance {α Ω : Type} {e : α → Tree} {A : Ω → Lang} {N : α → ℕ}
    {G : ∀ a, Ω → Str (N a) → Str (N a + 1)} (h : Evaluates e G (.oracle fun ω => (A ω).boolIndicator)) :
    ∃ C : ∀ a, List OracleGate × (Fin (N a + 1) → ℕ), (PTree e fun a => enc (⟨N a, C a⟩ : OracleInstance)) ∧
      ∀ a ω, OracleInstance.run ⟨N a, C a⟩ (A ω) = G a ω := by
  have hN := h.inputs
  obtain ⟨gates, out, hgates, hout, run⟩ := Computes.exists_gates (A := A) (e := ext e fun _ => ℕ)
    (n := fun p => N p.1) (f := fun p ω w => F2.toBool (orZero (G p.1 ω (ofList _ w)) p.2)) hN.weaken
    (Computes.apply (h.value.pull (e' := ext (ext e fun _ => ℕ) fun _ => List F2) (fun p => ⟨p.1.1, ofList _ p.2⟩) (by ptree))
      (fun p y => F2.toBool (orZero y p.1.2)) (by ptime))
  have hbefore : PTime (ext e fun _ => ℕ) fun p => before (fun i => gates ⟨p.1, i⟩) p.2 :=
    (PTime.var.range.map (f := fun (p : Σ _ : α, ℕ) i => (gates ⟨p.1, i⟩).length + 1)
      (hgates.pull (fun p : Σ _ : Σ _ : α, ℕ, ℕ => ⟨p.1.1, p.2⟩) (by ptree)).length.succ).listSumNat
  refine ⟨fun a => (together (N a) (fun i => gates ⟨a, i⟩) (fun i => out ⟨a, i⟩) (N a + 1),
    fun k => N a + before (fun i => gates ⟨a, i⟩) k.val + (gates ⟨a, k.val⟩).length), ?_, fun a ω => ?_⟩
  · refine PTree.node hN (PTree.node
      (show PTime e fun a => together (N a) (fun i => gates ⟨a, i⟩) (fun i => out ⟨a, i⟩) (N a + 1) from ?_)
      (show PTime e fun a (k : Fin (N a + 1)) => N a + before (fun i => gates ⟨a, i⟩) k.val + (gates ⟨a, k.val⟩).length from ?_))
    · refine hN.succ.range.flatMap (PTime.map (f := fun p : Σ _ : α, ℕ => move (N p.1) (before (fun i => gates ⟨p.1, i⟩) p.2))
        (hgates.append (by unfold copy; ptime)) ?_)
      exact ptime_move hN.weaken.weaken hbefore.weaken .var
    · have index : PTree (ext e fun a => Fin (N a + 1)) fun p => ext e (fun _ => ℕ) ⟨p.1, p.2.val⟩ := .self
      exact .lam (.fin hN.succ) ((hN.weaken.addNat (hbefore.pull _ index)).addNat (hgates.pull _ index).length)
  · funext x k
    obtain ⟨junk, -, eq, right⟩ := exec_together (A := A ω) (fun i => gates ⟨a, i⟩) (fun i => out ⟨a, i⟩) (List.ofFn x)
      (N a + 1)
    rw [List.length_ofFn] at eq right
    refine (congrArg (List.getD · _ 0) eq).trans ((right k k.2).trans ((run ⟨a, k⟩ ω x).trans ?_))
    simp [orZero, k.2]

end RangeAvoidance
