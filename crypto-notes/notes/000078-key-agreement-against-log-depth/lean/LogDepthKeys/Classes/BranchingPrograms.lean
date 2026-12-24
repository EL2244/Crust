import LogDepthKeys.Classes.Models

/-!
# The class `L/poly`

Branching programs compose: an input of the outer program is recomputed whenever it is read. We describe a program by
the list of the functions computed from its nodes, and build it from the sinks backwards.
-/

noncomputable section

namespace LogDepthKeys

open Complexity

/-- The branching programs of the statements, as a model. -/
def HasBranchingProgram : Model := fun ℓ f s => ∃ B : BranchingProgram (Fin ℓ) F2,
  ℓ + B.size ≤ s ∧ B.IsAcyclic ∧ ∀ x, B.Outputs (fun i => x i = 1) (f x) B.size

variable {ℓ m s N N' d : ℕ} {f : Str ℓ → F2} {l : List (Str ℓ → F2)}

/-- Each function in the list is constant, or reads one bit and goes on to a later function. -/
inductive IsDiagram : List (Str ℓ → F2) → Prop
  | nil : IsDiagram []
  | sink {l : List (Str ℓ → F2)} (c : F2) : IsDiagram l → IsDiagram ((fun _ => c) :: l)
  | query {l : List (Str ℓ → F2)} (i : Fin ℓ) {next : F2 → Str ℓ → F2} :
      IsDiagram l → (∀ b, next b ∈ l) → IsDiagram ((fun x => next (x i) x) :: l)

/-- With `N` more nodes, any program can compute `f` and go on to a node that depends on the result. -/
def CanBranch (N : ℕ) (f : Str ℓ → F2) : Prop :=
  ∀ l, IsDiagram l → ∀ next : F2 → Str ℓ → F2, (∀ b, next b ∈ l) →
    ∃ l', IsDiagram l' ∧ l ⊆ l' ∧ l'.length ≤ l.length + N ∧ (fun x => next (f x) x) ∈ l'

theorem CanBranch.mono (h : CanBranch N f) (hN : N ≤ N') : CanBranch N' f := fun l hl next mem =>
  (h l hl next mem).imp fun _ h => ⟨h.1, h.2.1, by omega, h.2.2.2⟩

theorem CanBranch.coord (i : Fin ℓ) : CanBranch 1 fun x : Str ℓ => x i := fun _ hl _ mem =>
  ⟨_, hl.query i mem, List.subset_cons_self _ _, le_rfl, List.mem_cons_self⟩

/-- To branch on a gate, branch on its first argument, and then in both cases on the second. -/
theorem HasDepth.canBranch (h : HasDepth (coords _) d f) : CanBranch (3 ^ d) f := by
  induction h with
  | input hf => exact hf.elim fun i hi => hi ▸ (CanBranch.coord i).mono (Nat.pow_pos three_pos)
  | const c => exact fun l hl _ mem => ⟨l, hl, fun _ => id, Nat.le_add_right _ _, mem c⟩
  | @gate d f g op _ _ hf hg =>
    intro l hl next mem
    obtain ⟨l₀, h₀, sub₀, length₀, zero⟩ := hg l hl (fun b => next (op 0 b)) fun _ => mem _
    obtain ⟨l₁, h₁, sub₁, length₁, one⟩ := hg l₀ h₀ (fun b => next (op 1 b)) fun _ => sub₀ (mem _)
    obtain ⟨l₂, h₂, sub₂, length₂, both⟩ := hf l₁ h₁ (fun a x => next (op a (g x)) x) fun a => by
      obtain rfl | rfl := F2.eq_zero_or_one a
      exacts [sub₁ zero, one]
    exact ⟨l₂, h₂, fun _ h => sub₂ (sub₁ (sub₀ h)), by rw [pow_succ]; omega, both⟩

/-- A run that has reached a sink stays there. -/
theorem outputs_unique {ι β : Type} {B : BranchingProgram ι β} {x : ι → Bool} {b b' : β} {t t' : ℕ}
    (h : B.Outputs x b t) (h' : B.Outputs x b' t') : b = b' := by
  have stays {b t} (h : B.Outputs x b t) (e : ℕ) : B.node (B.run x (t + e)) = .sink b := by
    induction e with
    | zero => exact h
    | succ e ih => rwa [← add_assoc, BranchingProgram.run, ih]
  exact BranchingProgram.Node.sink.inj ((stays h t').symm.trans (add_comm t' t ▸ stays h' t))

/-- Each node of a program for `f`, from the last to the first, is replaced by a branching on the bit of `g` that it
reads. -/
theorem HasBranchingProgram.canBranch {f : Str m → F2} (h : HasBranchingProgram f s) {g : Str ℓ → Str m}
    (hg : ∀ i, CanBranch N (g · i)) : CanBranch (s * N) fun x => f (g x) := by
  obtain ⟨B, size, acyclic, outputs⟩ := h
  intro l hl next mem
  let Replaced (l' : List (Str ℓ → F2)) (j : Fin B.size) : Prop :=
    ∃ v ∈ l', ∀ x t, B.run (fun i => g x i = 1) t = j → v x = next (f (g x)) x
  suffices ∀ e, ∃ l', IsDiagram l' ∧ l ⊆ l' ∧ l'.length ≤ l.length + e * N ∧ ∀ j, B.size ≤ j.val + e → Replaced l' j by
    obtain ⟨l', hl', sub, length, all⟩ := this s
    obtain ⟨v, hv, same⟩ := all B.start (by omega)
    exact ⟨l', hl', sub, length, funext (fun x => same x 0 rfl) ▸ hv⟩
  intro e
  induction e with
  | zero => exact ⟨l, hl, fun _ => id, by omega, fun j hj => absurd j.2 (by omega)⟩
  | succ e ih =>
    obtain ⟨l₁, h₁, sub₁, length₁, later⟩ := ih
    have step (j : Fin B.size) (hj : B.size ≤ j + (e + 1)) :
        ∃ l₂, IsDiagram l₂ ∧ l₁ ⊆ l₂ ∧ l₂.length ≤ l₁.length + N ∧ Replaced l₂ j := by
      cases node : B.node j with
      | sink c =>
        refine ⟨l₁, h₁, fun _ => id, by omega, next c, sub₁ (mem c), ?_⟩
        rintro x t rfl
        rw [outputs_unique node (outputs (g x))]
      | query i edge =>
        choose v hv same using fun b : F2 =>
          later (edge (b = 1)) (by have : j.val < _ := acyclic j i edge node (b = 1); omega)
        refine (hg i l₁ h₁ v hv).imp fun l₂ ⟨h₂, sub₂, length₂, new⟩ => ⟨h₂, sub₂, length₂, _, new, fun x t ht => ?_⟩
        exact same _ x (t + 1) (by simp only [BranchingProgram.run, ht, node])
    have := B.start.2
    obtain ⟨l₂, h₂, sub₂, length₂, new⟩ := step ⟨B.size - (e + 1), by omega⟩ (by simp only; omega)
    refine ⟨l₂, h₂, fun _ h => sub₂ (sub₁ h), by rw [Nat.succ_mul]; omega, fun j hj => ?_⟩
    by_cases old : B.size ≤ j + e
    · exact (later j old).imp fun _ h => ⟨sub₂ h.1, h.2⟩
    · rwa [show j = ⟨B.size - (e + 1), by omega⟩ from Fin.ext (by simp only; omega)]

/-- The function at the position `j` is constant, or reads one bit and goes on to a later position. -/
def IsNode (l : List (Str ℓ → F2)) (j : Fin l.length) : Prop := (∃ c, ∀ x, l.get j x = c) ∨
  ∃ (i : Fin ℓ) (edge : F2 → Fin l.length), (∀ b, j < edge b) ∧ ∀ x, l.get j x = l.get (edge (x i)) x

theorem IsNode.cons {j : Fin l.length} (h : IsNode l j) : IsNode (f :: l) j.succ :=
  h.imp_right fun ⟨i, edge, later, same⟩ => ⟨i, fun b => (edge b).succ, fun b => Nat.succ_lt_succ (later b), same⟩

theorem IsDiagram.isNode (h : IsDiagram l) (j : Fin l.length) : IsNode l j := by
  induction h with
  | nil => exact j.elim0
  | sink c _ ih => exact Fin.cases (.inl ⟨c, fun _ => rfl⟩) (fun j => (ih j).cons) j
  | query i _ mem ih =>
    refine Fin.cases ?_ (fun j => (ih j).cons) j
    choose edge same using fun b => List.get_of_mem (mem b)
    exact .inr ⟨i, fun b => (edge b).succ, fun _ => Nat.succ_pos _, fun x => congrFun (same (x i)).symm x⟩

/-- A diagram is a branching program. -/
theorem IsDiagram.hasBranchingProgram (h : IsDiagram l) (hf : f ∈ l) : HasBranchingProgram f (ℓ + l.length) := by
  have exists_node (j) : ∃ node : BranchingProgram.Node (Fin ℓ) F2 l.length,
      (∀ c, node = .sink c → ∀ x, l.get j x = c) ∧
      ∀ i edge, node = .query i edge → (∀ b, j < edge b) ∧ ∀ x, l.get j x = l.get (edge (x i = 1)) x := by
    obtain ⟨c, same⟩ | ⟨i, edge, later, same⟩ := h.isNode j
    · exact ⟨.sink c, by rintro _ ⟨⟩; exact same, nofun⟩
    · refine ⟨.query i fun b => edge (F2.ofBool b), nofun, ?_⟩
      rintro _ _ ⟨⟩
      exact ⟨fun _ => later _, fun x => (same x).trans (congrArg (fun b => l.get (edge b) x) (F2.ofBool_toBool _).symm)⟩
  choose node sink query using exists_node
  obtain ⟨start, rfl⟩ := List.get_of_mem hf
  let B : BranchingProgram (Fin ℓ) F2 := ⟨l.length, start, node⟩
  refine ⟨B, le_rfl, fun j i edge h => (query j i edge h).1, fun x => ?_⟩
  -- Until it reaches a sink, the run moves forward through nodes with the same value.
  have progress (t : ℕ) : B.Outputs (fun i => x i = 1) (l.get start x) t ∨
      t ≤ B.run (fun i => x i = 1) t ∧ l.get (B.run (fun i => x i = 1) t) x = l.get start x := by
    induction t with
    | zero => exact .inr ⟨Nat.zero_le _, rfl⟩
    | succ t ih =>
      rw [BranchingProgram.Outputs] at ih ⊢
      cases here : B.node (B.run (fun i => x i = 1) t) with
      | sink c =>
        simp only [BranchingProgram.run, here] at ih ⊢
        exact .inl (ih.elim id fun h => by rw [← h.2, sink _ c here])
      | query i edge =>
        simp only [BranchingProgram.run, here] at ih ⊢
        obtain ⟨far, value⟩ := ih.resolve_left nofun
        exact .inr ⟨far.trans_lt ((query _ i edge here).1 _), ((query _ i edge here).2 x).symm.trans value⟩
  exact (progress B.size).resolve_right fun h => h.1.not_gt (Fin.isLt _)

theorem HasBranchingProgram.mono {s' : ℕ} (h : HasBranchingProgram f s) (hs : s ≤ s') : HasBranchingProgram f s' :=
  h.imp fun _ h => ⟨h.1.trans hs, h.2⟩

/-- Branch on `f` to two sinks. -/
theorem CanBranch.exists_diagram (h : CanBranch N f) : ∃ l, IsDiagram l ∧ l.length ≤ 2 + N ∧ f ∈ l := by
  obtain ⟨l, hl, -, length, mem⟩ := h _ ((IsDiagram.nil.sink 0).sink 1) (fun c _ => c) fun b => by
    obtain rfl | rfl := F2.eq_zero_or_one b <;> simp
  exact ⟨l, hl, length, mem⟩

theorem CanBranch.hasBranchingProgram (h : CanBranch N f) : HasBranchingProgram f (ℓ + N + 2) :=
  let ⟨_, hl, _, mem⟩ := h.exists_diagram
  (hl.hasBranchingProgram mem).mono (by omega)

theorem isRobust_hasBranchingProgram : IsRobust HasBranchingProgram where
  mono := .mono
  formula hd hℓ hf := hf.canBranch.hasBranchingProgram.mono
    (add_le_two_pow_eight hd hℓ (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _))
  comp {_ _ d _ _} hd hℓ hf hg := (hf.canBranch fun i => (hg i).canBranch CanBranch.coord).hasBranchingProgram.mono
    (add_le_two_pow_eight hd hℓ (by rw [mul_one, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)))

end LogDepthKeys
