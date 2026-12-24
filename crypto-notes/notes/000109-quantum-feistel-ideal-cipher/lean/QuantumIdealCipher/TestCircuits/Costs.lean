import QuantumIdealCipher.TestCircuits.Basic

/-! # Bounding the cost of a test circuit

`cost` charges each step for its deepest tree. That is too much for a search in a large table that is nearly empty, so
`Costs` also follows a set of control values through the circuit, whatever the outcomes of the tests. -/

noncomputable section
namespace QuantumIdealCipher
variable {C W : Type} [Fintype W] [DecidableEq W]

/-- With tables of `s` cells, our circuits cost `O(s³)` in equality tests and `O(s²)` in uniformity tests. -/
def TestKind.degree : TestKind → ℕ
  | .equality => 3
  | .uniformity => 2

/-- Whatever the outcomes of its tests, the step takes the control values in `P` into `Q`. -/
def Step.Sends (S : Step C W) (P Q : Set C) : Prop := ∀ c ∈ P, ∀ passes, S.next passes c ∈ Q

namespace TestCircuit

/-- From the control values in `P`, the circuit ends in `Q` and costs at most `cost kind` for each kind of test. -/
def Costs : TestCircuit C W → Set C → Set C → (TestKind → ℝ) → Prop
  | [], P, Q, cost => P ⊆ Q ∧ ∀ kind, 0 ≤ cost kind
  | S :: T, P, Q, cost =>
    ∃ (M : Set C) (d : TestKind → ℕ), S.Sends P M ∧ (∀ c ∈ P, ∀ kind, S.depth kind c ≤ d kind) ∧
      Costs T M Q fun kind => cost kind - √(d kind)

/-- No step leaves the set `P` of control values. -/
def Preserves (T : TestCircuit C W) (P : Set C) : Prop := ∀ S ∈ T, S.Sends P P

variable {T T' : TestCircuit C W} {P P' Q Q' R : Set C} {a b : TestKind → ℝ}

theorem Costs.mono (h : T.Costs P Q a) (hP : P' ⊆ P) (hQ : Q ⊆ Q') (hab : ∀ kind, a kind ≤ b kind) :
    T.Costs P' Q' b := by
  induction T generalizing P P' a b with
  | nil => exact ⟨hP.trans (h.1.trans hQ), fun k => (h.2 k).trans (hab k)⟩
  | cons S T ih =>
    obtain ⟨M, d, sends, depth, rest⟩ := h
    exact ⟨M, d, fun c hc => sends c (hP hc), fun c hc => depth c (hP hc),
      ih rest (fun _ h => h) fun k => sub_le_sub_right (hab k) _⟩

theorem Costs.le (h : T.Costs P Q a) (hab : ∀ kind, a kind ≤ b kind) : T.Costs P Q b :=
  h.mono (fun _ h => h) (fun _ h => h) hab

theorem Costs.nonneg (h : T.Costs P Q a) (kind : TestKind) : 0 ≤ a kind := by
  induction T generalizing P a with
  | nil => exact h.2 kind
  | cons S T ih =>
    obtain ⟨M, d, -, -, rest⟩ := h
    linarith [ih rest, Real.sqrt_nonneg (d kind)]

theorem Costs.append (h : T.Costs P Q a) (h' : T'.Costs Q R b) :
    Costs (T ++ T') P R fun kind => a kind + b kind := by
  induction T generalizing P a with
  | nil => exact h'.mono h.1 (fun _ h => h) fun k => le_add_of_nonneg_left (h.2 k)
  | cons S T ih =>
    obtain ⟨M, d, sends, depth, rest⟩ := h
    exact ⟨M, d, sends, depth, (ih rest).le fun k => by linarith⟩

theorem costs_singleton {S : Step C W} (d : TestKind → ℕ) (sends : S.Sends P Q)
    (depth : ∀ c ∈ P, ∀ kind, S.depth kind c ≤ d kind) : Costs [S] P Q fun kind => √(d kind) :=
  ⟨Q, d, sends, depth, fun _ h => h, fun _ => (sub_self _).ge⟩

/-- A bound for all outcomes is a bound for the outcomes of symbolic executions. -/
theorem Costs.costAtMost (h : T.Costs P Q a) (kind : TestKind) : T.CostAtMost P kind (a kind) := by
  induction T generalizing P a with
  | nil => exact ⟨fun _ => 0, by simpa using h.2 kind, fun _ _ _ _ _ j => j.elim0⟩
  | cons S T ih =>
    obtain ⟨M, d, sends, depth, rest⟩ := h
    obtain ⟨ds, sum, bound⟩ := ih rest
    refine ⟨Fin.cons (α := fun _ => ℕ) (d kind) ds, ?_, fun K hK c hc x => Fin.cases (depth c hc kind) fun j => ?_⟩
    · refine (Fin.sum_univ_succ _).trans_le ?_
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · refine bound K hK (S.run (Passes K) (c, x)).1 ?_ (S.run (Passes K) (c, x)).2 j
      rw [Step.run_eq]
      exact sends c hc _

theorem preserves_univ (T : TestCircuit C W) : T.Preserves .univ := fun _ _ _ _ _ => trivial

theorem Preserves.append (h : T.Preserves P) (h' : T'.Preserves P) : Preserves (T ++ T') P :=
  fun S hS => (List.mem_append.1 hS).elim (h S) (h' S)

variable [Fintype C]

/-- A step permutes a finite set that it does not leave, so its inverse does not leave it either. -/
theorem Preserves.inv (h : T.Preserves P) : T.inv.Preserves P := by
  intro S' hS' c hc o
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hS')
  obtain ⟨c', hc', rfl⟩ :=
    ((P.toFinite.injOn_iff_bijOn_of_mapsTo fun c hc => h S hS c hc o).1 (S.next_injective o).injOn).surjOn hc
  have back := congrArg Prod.fst (S.run_inv_run (fun k (_ : W → F2) => o k) (c', 0))
  simp only [Step.run_eq] at back
  rwa [back]

/-- The cost of the tests of one kind, from any control value. -/
def cost (T : TestCircuit C W) (kind : TestKind) : ℝ :=
  (T.map fun S => √(Finset.univ.sup fun c => S.depth kind c : ℕ)).sum

@[simp] theorem cost_nil (kind : TestKind) : cost ([] : TestCircuit C W) kind = 0 := rfl

@[simp] theorem cost_append (T T' : TestCircuit C W) (kind : TestKind) :
    cost (T ++ T') kind = T.cost kind + T'.cost kind := by
  simp [cost]

theorem cost_cons (S : Step C W) (T : TestCircuit C W) (kind : TestKind) :
    cost (S :: T) kind = cost [S] kind + T.cost kind := cost_append [S] T kind

theorem cost_singleton_le {S : Step C W} {kind : TestKind} {d : ℕ} (h : ∀ c, S.depth kind c ≤ d) :
    cost [S] kind ≤ √d := by
  simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 (Finset.sup_le fun c _ => h c))

theorem cost_nonneg (T : TestCircuit C W) (kind : TestKind) : 0 ≤ T.cost kind := by
  induction T with
  | nil => exact le_rfl
  | cons S T ih => exact add_nonneg (Real.sqrt_nonneg _) ih

@[simp] theorem cost_linear (π : Equiv.Perm C) (M : C → (Matrix W W F2)ˣ) (kind : TestKind) :
    cost [.linear π M] kind = 0 :=
  le_antisymm ((cost_singleton_le (d := 0) fun _ => le_rfl).trans (by simp)) (cost_nonneg _ _)

@[simp] theorem cost_inv (T : TestCircuit C W) (kind : TestKind) : T.inv.cost kind = T.cost kind := by
  induction T with
  | nil => rfl
  | cons S T ih =>
    rw [inv_cons, cost_append, ih, cost_cons S T, add_comm]
    simp [cost]

theorem Preserves.costs (h : T.Preserves P) : T.Costs P P T.cost := by
  induction T with
  | nil => exact ⟨fun _ h => h, fun _ => le_rfl⟩
  | cons S T ih =>
    refine ⟨P, fun kind => Finset.univ.sup fun c => S.depth kind c, h S List.mem_cons_self,
      fun c _ kind => Finset.le_sup (f := fun c => S.depth kind c) (Finset.mem_univ c), ?_⟩
    exact (ih fun S hS => h S (List.mem_cons_of_mem _ hS)).le fun kind => by simp [cost]

end TestCircuit

end QuantumIdealCipher
