import QuantumIdealCipher.Oracles.Soundness
import QuantumIdealCipher.Gates.Steps
import Shared.Complexity.PolyTime

/-! # The compressed oracle is efficient

Each of its seven steps is, in the right basis, a classical reversible computation that takes polynomial time in both
directions. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity
set_option synthInstance.maxSize 2048
variable {α : Type} {e : α → Complexity.Tree} {F : α → Type} {O : ∀ a, F a → QGate}

/-- If `g` is the effect of a step on the basis of its tests, and `g` is computed and undone in polynomial time, then
the step and its inverse are efficient. -/
theorem EfficientOp.step_and_inv {C W : α → Type} [∀ a, Coded (C a)] [∀ a, Fintype (C a)] [∀ a, DecidableEq (C a)]
    [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, DecidableEq (W a)] {n : α → ℕ} (hC : Stored e C) (hW : Listed e W)
    (hn : PTime e n) (S : ∀ a, Step (C a) (W a)) (kind : TestKind) (hkind : ∀ a, (S a).kind = kind)
    (g g' : ∀ a, C a × (W a → Word (n a)) → C a × (W a → Word (n a))) (run : ∀ a u, (S a).classical (n a) u = g a u)
    (undo : ∀ a u, g' a (g a u) = u) (hg : PTime (ext e fun a => C a × (W a → Word (n a))) fun p => g p.1 p.2)
    (hg' : PTime (ext e fun a => C a × (W a → Word (n a))) fun p => g' p.1 p.2) :
    EfficientOp e O True (fun a _ => (S a).op (n a)) (fun _ => 0) ∧
      EfficientOp e O True (fun a _ => (S a).inv.op (n a)) fun _ => 0 := by
  have forwards (S : ∀ a, Step (C a) (W a)) (hkind : ∀ a, (S a).kind = kind)
      (embeds : PEmbedding e fun a (p : Unit × _) => (p.1, (S a).classical (n a) p.2)) :
      EfficientOp e O True (fun a _ => (S a).op (n a)) fun _ => 0 :=
    (step (S := fun a (_ : Unit) => S a) (.const _) hC hW hn (uniformity := fun _ => kind = .uniformity) (by ptime)
      (fun a _ => by rw [hkind]) embeds).rename (fun _ u => ((), u)) (fun _ p => p.2) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ _ _ => rfl
  have kind_inv (a) : (S a).inv.kind = (S a).kind := by cases S a <;> rfl
  have run' (a) : ∀ u, ((S a).classical (n a)).symm u = g' a u :=
    ((S a).classical (n a)).surjective.forall.2 fun u => by rw [Equiv.symm_apply_apply, run, undo]
  refine ⟨forwards S hkind ?_, forwards _ (fun a => (kind_inv a).trans (hkind a)) ?_⟩
  · simp only [run]
    exact .of_inverse (fun a p => (p.1, g' a p.2)) (by simp only [undo, implies_true])
  · simp only [show ∀ a u, (S a).inv.classical (n a) u = g' a u from run']
    exact .of_inverse (fun a p => (p.1, g a p.2)) fun a p => by simp only [← run, ← run', Equiv.apply_symm_apply]

namespace Query

/-! ## The four kinds of step, as functions of the registers -/

/-- The registers of the circuit. -/
abbrev Content (σ : Shape) (s n : ℕ) : Type := (σ.Request × Hidden σ s) × (σ.Port ⊕ Cells σ s → Word n)

section
variable {σ : Shape} {s n : ℕ}

theorem finds_iff {c : Labels σ s} {hit : Fin s → Prop} {v : Spot s × Bool} : c.Finds hit v ↔
    (∀ i, c.1 i ≠ none ↔ i.val < v.1.1.val + if v.2 = true then 1 else 0) ∧
      (v.2 = false → (c.2 v.1.1).val = v.1.2.val) ∧ ∀ i, hit i ↔ v.2 = true ∧ i.val = v.1.2.val := by
  obtain ⟨spot, _ | _⟩ := v <;> simp [Labels.Finds, Labels.Occupied, Fin.ext_iff, Spot.target]

/-- The result of the search. -/
def result : Content σ s n → Cursor s
  | (((back, tag), labels, _), x) =>
    labels.find fun i => labels.1 i = some tag ∧ ∀ a, x (.inr (i, σ.asked back a)) = x (.inl (.inl a))

def afterLook (u : Content σ s n) : Content σ s n := ((u.1.1, u.1.2.1, Equiv.swap none (result u) u.1.2.2), u.2)

def afterTest : Content σ s n → Content σ s n
  | ((request, labels, cursor), x) =>
    ((request, labels, cursor.map fun v => (v.1, if ∀ l, x (.inr (v.1.1, .inr (true, l))) = 0 then !v.2 else v.2)), x)

def afterAdd : Content σ s n → Content σ s n
  | (c, x) =>
    let answer (l) := c.2.2.elim 0 fun v => if v.2 = true then x (.inr (v.1.1, .inr (true, l))) else 0
    (c, fun i => x i + Sum.elim (Sum.elim (fun _ => 0) answer) (fun _ => 0) i)

/-- `Table.put`, or with `undo` its inverse. -/
def afterPut (undo : Bool) (spot : Spot s) : Content σ s n → Content σ s n
  | (((back, tag), (tags, dice), cursor), x) =>
    let here := if undo = true then spot.1 else spot.target
    let query := Point.entry ⟨back, tag, fun a => x (.inl (.inl a))⟩ 0
    let tags' (i) := if i = here then Equiv.swap none (some tag) (tags (spot.swap i)) else tags (spot.swap i)
    let dice' (i) := if i = spot.1 then Fin.ofNat _ (Equiv.swap spot.2.val 0 (dice i).val) else dice i
    let words (c : Cells σ s) := if c.1 = here
      then x (.inr (spot.swap c.1, σ.turn back c.2)) + query.word (if undo = true then σ.turn back c.2 else c.2)
      else x (.inr (spot.swap c.1, c.2))
    (((back, tag), (tags', dice'), cursor), Sum.elim (fun i => x (.inl i)) words)

def afterRestore (undo : Bool) (u : Content σ s n) : Content σ s n :=
  u.1.2.2.elim u fun v => if v.2 = true then afterPut undo v.1 u else u

variable (u : Content σ s n)

theorem classical_look : (look σ s).classical n u = afterLook u := by
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  refine Prod.ext (next_look (o := fun _ a => combine (state z y T cursor).2 a = 0) z T cursor fun i a _ => ?_) rfl
  simp [compare, state, xor_eq_zero]

theorem classical_test : (test σ s).classical n u = afterTest u := by
  obtain ⟨⟨request, labels, _ | ⟨spot, found⟩⟩, x⟩ := u
  · exact Prod.ext (next_test_none (fun _ a => combine x a = 0) ..) rfl
  · exact Prod.ext ((next_test (fun _ a => combine x a = 0) ..).trans (by simp [afterTest, Shape.answered])) rfl

theorem classical_add : (add σ s).classical n u = afterAdd u := by
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  refine (run_add z y T cursor fun _ x a => combine x a = 0).trans (Prod.ext rfl (funext fun i => ?_))
  obtain _ | ⟨spot, _ | _⟩ := cursor <;> rcases i with (_ | _) | _ <;>
    simp [afterAdd, state, answer, Table.output, Shape.answered]

theorem ofNat_swap {t : ℕ} (p d : Fin (t + 1)) : Fin.ofNat (t + 1) (Equiv.swap p.val 0 d.val) = Equiv.swap p 0 d :=
  (congrArg _ (Fin.val_injective.swap_apply p 0 d)).trans (Fin.ofNat_val_eq_self _)

theorem state_put (z : Point σ (Word n)) (y) (T : Table σ s (Word n)) (cursor spot) :
    state z y (T.put z spot) cursor = afterPut false spot (state z y T cursor) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl)) (funext ?_)
  · have tag := Labels.put_tag z.tag spot T.1 (spot.swap i)
    simp only [spot.swap_swap, spot.swap_eq] at tag
    exact tag
  · obtain rfl | other := eq_or_ne i spot.1
    · refine .trans ?_ ((ite_eq_left rfl).trans (ofNat_swap spot.2 (T.1.2 spot.1))).symm
      simp [state, Table.put, Labels.put, Equiv.piCongrRight]
    · exact (Labels.put_die _ _ other).trans (ite_eq_right other).symm
  · rintro (i | c)
    · rfl
    · exact if_ctx_congr (spot.swap_eq _) (fun here => by rw [(spot.swap_eq _).2 here]; rfl) fun _ => rfl

theorem classical_restore : (restore σ s).classical n u = afterRestore false u := by
  obtain ⟨z, y, T, cursor, rfl⟩ := state_surjective u
  refine (run_restore z y T cursor fun _ x a => combine x a = 0).trans ?_
  obtain _ | ⟨spot, _ | _⟩ := cursor
  exacts [rfl, rfl, state_put ..]

theorem afterLook_afterLook : afterLook (afterLook u) = u :=
  congrArg (fun cursor => ((u.1.1, u.1.2.1, cursor), u.2)) (Equiv.swap_apply_self none (result u) u.1.2.2)

theorem afterTest_afterTest : afterTest (afterTest u) = u := by
  obtain ⟨⟨request, labels, _ | v⟩, x⟩ := u
  · rfl
  · simp only [afterTest, Option.map_some]
    split_ifs <;> simp

theorem afterAdd_afterAdd : afterAdd (afterAdd u) = u :=
  Prod.ext rfl (funext fun i => by rcases i with (_ | _) | _ <;> simp [afterAdd, add_add_cancel_right])

theorem afterRestore_afterRestore : afterRestore true (afterRestore false u) = u := by
  obtain ⟨⟨request, labels, _ | ⟨spot, _ | _⟩⟩, x⟩ := u
  iterate 2 rfl
  have back (i) : spot.swap i = spot.target ↔ i = spot.1 := by rw [← spot.swap_eq, spot.swap_swap]
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) rfl)) (funext ?_)
  · by_cases here : i = spot.1 <;> simp [afterRestore, afterPut, back, here]
  · obtain rfl | other := eq_or_ne i spot.1
    · simp only [afterRestore, afterPut, Option.elim_some, ite_true, ofNat_swap, Equiv.swap_apply_self]
    · simp [afterRestore, afterPut, other]
  · rintro (i | ⟨i, p⟩)
    · rfl
    · by_cases here : i = spot.1 <;> simp [afterRestore, afterPut, back, here, add_add_cancel_right]

end

/-! ## Polynomial time -/

variable {σ : α → Shape} [∀ a, Coded (σ a).Tag] {s n : α → ℕ} {u : ∀ a, Content (σ a) (s a) (n a)}
  (keyWords : PTime e fun a => (σ a).keyWords) (width : PTime e fun a => (σ a).width)
  (invertible : PTime e fun a => (σ a).invertible) (hs : PTime e s) (hn : PTime e n)
include keyWords width invertible hs hn

omit hn in
@[ptime] theorem ptime_result (hu : PTime e u) : PTime e fun a => result (u a) := by
  refine PTime.of_unique (p := fun a cursor => ∀ v, cursor = some v ↔ result (u a) = some v) (by ptime) ?_
    fun _ _ => Option.ext_iff.symm
  simp only [result, Labels.find_eq_some, finds_iff, Shape.asked, Sum.map, Function.comp_def, id]
  ptime

@[ptime] theorem ptime_afterRestore (undo : Bool) (hu : PTime e u) : PTime e fun a => afterRestore undo (u a) := by
  simp only [afterRestore, afterPut, Spot.swap, Spot.target, Equiv.swap_apply_def, Shape.turn, Sum.map, Point.entry,
    Pi.zero_apply, Function.comp_def, id]
  ptime

/-- **One query to a compressed oracle is efficient.** -/
theorem efficient_circuit (tags : Stored e fun a => (σ a).Tag) :
    EfficientOp e O True (fun a _ => (circuit (σ a) (s a)).op (n a)) fun _ => 0 := by
  have spots : Stored e fun a => Spot (s a) := .of_listed (by ptime)
  have step := EfficientOp.step_and_inv (O := O) (C := fun a => (σ a).Request × Hidden (σ a) (s a))
    (W := fun a => (σ a).Port ⊕ Cells (σ a) (s a)) (by ptime) (by ptime) hn
  obtain ⟨look, unlook⟩ := step (fun _ => look _ _) .equality (fun _ => rfl) (fun _ => afterLook) (fun _ => afterLook)
    (fun _ => classical_look) (fun _ => afterLook_afterLook) (by polytime) (by polytime)
  obtain ⟨test, untest⟩ := step (fun _ => test _ _) .uniformity (fun _ => rfl) (fun _ => afterTest) (fun _ => afterTest)
    (fun _ => classical_test) (fun _ => afterTest_afterTest) (by polytime) (by polytime)
  obtain ⟨add, -⟩ := step (fun _ => add _ _) .equality (fun _ => rfl) (fun _ => afterAdd) (fun _ => afterAdd)
    (fun _ => classical_add) (fun _ => afterAdd_afterAdd) (by polytime) (by polytime)
  obtain ⟨restore, takeOut⟩ := step (fun _ => restore _ _) .equality (fun _ => rfl) (fun _ => afterRestore false)
    (fun _ => afterRestore true) (fun _ => classical_restore) (fun _ => afterRestore_afterRestore) (by ptime) (by ptime)
  refine ((((((look.comp takeOut).comp test).comp add).comp untest).comp restore).comp unlook).congr (fun a _ => ?_)
    fun _ => rfl
  simp only [circuit, TestCircuit.op_append, TestCircuit.op_inv, decompress, TestCircuit.op, Matrix.one_mul,
    conjTranspose_mul, Step.op_inv, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Query
end QuantumIdealCipher
