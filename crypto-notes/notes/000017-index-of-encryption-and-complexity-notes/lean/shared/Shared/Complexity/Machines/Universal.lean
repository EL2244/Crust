import Shared.Complexity.PolyTime.Bridge

/-! A universal machine. Every string describes a Turing machine, every machine has a description that may be followed by
anything, and the described machine is simulated in time polynomial in the description and in the number of steps. -/

noncomputable section

namespace Complexity.TuringMachine

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {M : α → TuringMachine}

/-! ## Machines that depend on the parameters -/

/-- An action as a tuple. -/
def Action.data {q k : ℕ} (a : Action q k) : Option (Fin q) × ℤ × (Fin k → Option Bool) × (Fin k → ℤ) × List Bool :=
  (a.next, a.inputMove.offset, a.write, fun j => (a.move j).offset, a.print.toList)

/-- What a machine sees. -/
abbrev View (M : TuringMachine) : Type := Option (Fin M.states) × Option Bool × (Fin M.tapes → Option Bool)

/-- The dimensions and the actions of the machine are computed in polynomial time. -/
structure UMachine (e : α → Tree) (M : α → TuringMachine) : Prop where
  states : PTime e fun a => (M a).states
  tapes : PTime e fun a => (M a).tapes
  start : PTime e fun a => (M a).start
  action : PTime (ext e fun a => (M a).View) fun p => ((M p.1).totalAction p.2).data

theorem UMachine.const (M : TuringMachine) : UMachine e fun _ => M :=
  ⟨.const _, .const _, .const M.start, .app (fun _ v => (M.totalAction v).data) _ (.const _) .var⟩

theorem UMachine.pull (h : UMachine e M) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UMachine e' fun a => M (φ a) :=
  ⟨h.states.pull φ hφ, h.tapes.pull φ hφ, h.start.pull φ hφ,
    h.action.pull (fun p : Σ a, (M (φ a)).View => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => (M a).View)⟩

/-- All parts of the configuration are computed in polynomial time. -/
structure UConfig (e : α → Tree) (c : ∀ a, (M a).Config) : Prop where
  state : PTime e fun a => (c a).state
  inputHead : PTime e fun a => (c a).inputHead
  tape : PTime (ext (ext e fun a => Fin (M a).tapes) fun _ => ℤ) fun p => (c p.1.1).tape p.1.2 p.2
  head : PTime (ext e fun a => Fin (M a).tapes) fun p => (c p.1).head p.2
  output : PTime e fun a => (c a).output

theorem UConfig.step {c : ∀ a, (M a).Config} {x : α → List Bool} (h : UConfig e c) (hM : UMachine e M) (hx : PTime e x)
    (le : ∀ a, (c a).inputHead ≤ (x a).length + 1) : UConfig e fun a => (M a).step (x a) (c a) := by
  have cell : PTime e fun a => inputCell (x a) (c a).inputHead :=
    (PTime.ite (.eq h.inputHead (.const 0)) (.const none) (hx.getElem? (h.inputHead.subNat (.const 1)))).congr fun a => by
      cases (c a).inputHead <;> simp [inputCell]
  have view : PTime e fun a => (c a).view (x a) := h.state.pair (cell.pair (.lam (.fin hM.tapes)
    (h.tape.subst (f := fun p : Σ a, Fin (M a).tapes => (c p.1).tape p.2) h.head)))
  have act := hM.action.subst (f := fun a v => ((M a).totalAction v).data) view
  simp only [step_eq (le _)]
  exact ⟨act.fst, (h.inputHead.natCastInt.addInt act.snd.fst).toNat.minNat hx.length.succ,
    .ite (.eq .var h.head.weaken) act.snd.snd.fst.unlam.weaken h.tape, h.head.addInt act.snd.snd.snd.fst.unlam,
    h.output.append act.snd.snd.snd.snd⟩

variable {n s o t : α → ℕ} {x : α → List Bool}

theorem UConfig.snapshot {c : ∀ a, (M a).Config} (h : UConfig e c) (hM : UMachine e M) (hn : PTime e n) (hs : PTime e s)
    (ho : PTime e o) : PTime e fun a => (c a).snapshot (n a) (s a) (o a) :=
  have two := (PTime.const 2).mulNat hs
  have place : PTime (ext (ext e fun a => Fin (M a).tapes) fun p => Fin (2 * s p.1 + 1))
    fun p => (p.2.val : ℤ) - (s p.1.1 : ℤ) := by ptime
  (h.state.pair ((h.inputHead.minNat hn.succ).finMk.pair
    (.pair (.lam (.fin hM.tapes) (.lam (.fin two.succ.weaken)
        (h.tape.substAlong (f := fun p : Σ a, Fin (M a).tapes => (c p.1).tape p.2) Sigma.fst ptree_ext place)))
      (.lam (.fin hM.tapes) ((h.head.addInt hs.weaken.natCastInt).toNat.minNat two.weaken).finMk)))).pair
    (show PTime e fun a => ((c a).snapshot (n a) (s a) (o a)).2 from PTime.take ho h.output)

theorem uConfig_config {p : ∀ a, (M a).Snapshot (n a) (s a) (o a)} (hp : PTime e p) (hs : PTime e s) :
    UConfig e fun a => (p a).config := by
  refine ⟨hp.fst.fst, hp.fst.snd.fst, ?_, ?_, hp.snd⟩ <;> dsimp only [Snapshot.config] <;> ptime

theorem UMachine.bounded_snapshot (hM : UMachine e M) (hn : PTime e n) (hs : PTime e s) (ho : PTime e o) :
    Bounded e fun a => (M a).Snapshot (n a) (s a) (o a) :=
  .prod (by have := hM.states; have := hM.tapes; ptime) (.list (.const Bool) ho.pbound)

theorem UMachine.snapshot_step {p : ∀ a, (M a).Snapshot (x a).length (s a) (o a)} (hM : UMachine e M) (hx : PTime e x)
    (hs : PTime e s) (ho : PTime e o) (hp : PTime e p) : PTime e fun a => (p a).step (x a) :=
  ((uConfig_config hp hs).step hM hx fun a => Nat.le_of_lt_succ (p a).1.2.1.2).snapshot hM hx.length hs ho

theorem UMachine.run_zero (hM : UMachine e M) : UConfig e fun a => (M a).run (x a) 0 :=
  ⟨hM.start.some, .const 1, .const none, .const (0 : ℤ), .const []⟩

theorem UMachine.run (hM : UMachine e M) (hx : PTime e x) (ht : PTime e t) : UConfig e fun a => (M a).run (x a) (t a) := by
  have exact (a) (i) (hi : i ≤ t a) : (((M a).run (x a) i).snapshot (x a).length (t a) (t a)).config = (M a).run (x a) i :=
    config_snapshot_run (fun u hu k => ((M a).natAbs_head_le _ u k).trans (hu.trans hi)) (((M a).length_output_le _ i).trans hi)
  have := PTime.recurrence (σ := fun a i => ((M a).run (x a) i).snapshot (x a).length (t a) (t a))
    (f := fun a _ p => p.step (x a)) (hM.bounded_snapshot hx.length ht ht)
    (fun a i hi => by rw [Snapshot.step, exact a i hi.le]; rfl) ht (hM.run_zero.snapshot hM hx.length ht ht)
    (((hM.pull _ ptree_ext).pull _ ptree_ext).snapshot_step hx.weaken.weaken ht.weaken.weaken ht.weaken.weaken .var)
  simpa only [exact _ _ le_rfl] using uConfig_config this ht

theorem UMachine.result (hM : UMachine e M) (hx : PTime e x) (ht : PTime e t) : PTime e fun a => (M a).result (x a) (t a) :=
  have h := hM.run hx ht
  .ite (.eq h.state .none) h.output.some .none

/-! ## Descriptions -/

namespace Description

/-- The trees along the right spine. -/
def spine : Tree → List Tree
  | .nil => []
  | .node l r => l :: spine r

theorem enc_spine (d : Tree) : enc (spine d) = d := by
  induction d with
  | nil => rfl
  | node l r _ ih => exact congrArg (Tree.node l) ih

theorem enc_rows (d : Tree) : enc ((spine d).map spine) = d := by
  induction d with
  | nil => rfl
  | node l r _ ih => exact congrArg₂ Tree.node (enc_spine l) ih

/-- The list of lists whose code begins the string. -/
def rows (w : List Bool) : List (List Tree) := (spine (Tree.parse w).fst).map spine

theorem rows_encode (d : List (List Tree)) (w : List Bool) : rows (encode d ++ w) = d :=
  enc_injective (by rw [rows, enc_rows, encode, Tree.parse_word_append]; rfl)

variable {X Y : Type} [Coded X] [Coded Y] [Finite Y]

/-- The partial function whose graph is listed in `T`. -/
def lookup (T : List Tree) (x : X) : Option Y := (allOf Y).find? fun y => decide (enc (x, y) ∈ T)

/-- The graph of a partial function. -/
def graph [Finite X] (g : X → Option Y) : List Tree := (allOf X).filterMap fun x => (g x).map fun y => enc (x, y)

theorem lookup_graph [Finite X] (g : X → Option Y) (x : X) : lookup (graph g) x = g x := by
  have mem (y : Y) : enc (x, y) ∈ graph g ↔ g x = some y := by simp [graph, enc_injective.eq_iff]
  cases h : (lookup (graph g) x : Option Y) with
  | none =>
    exact (Option.eq_none_iff_forall_ne_some.2 fun y hy =>
      List.find?_eq_none.1 h y (mem_allOf y) (decide_eq_true ((mem y).2 hy))).symm
  | some y => exact ((mem y).1 (by simpa using List.find?_some h)).symm

theorem ptime_lookup {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] {T : α → List Tree}
    {x : ∀ a, X a} (hY : Listed e Y) (hT : PTime e T) (hx : PTime e x) :
    PTime e fun a => (lookup (T a) (x a) : Option (Y a)) := by
  have : PTime (ext e Y) fun p => enc (x p.1, p.2) := PTree.node hx.weaken PTime.var
  unfold lookup
  ptime

def toMove : Option Bool → Move
  | none => .stay
  | some false => .left
  | some true => .right

def ofMove : Move → Option Bool
  | .stay => none
  | .left => some false
  | .right => some true

theorem toMove_ofMove (m : Move) : toMove (ofMove m) = m := by cases m <;> rfl

/-- The machine with `q + 1` states and `k` tapes whose actions are looked up in five tables. -/
@[reducible] def machine (q k s : ℕ) (T : ℕ → List Tree) : TuringMachine where
  states := q + 1
  tapes := k
  start := ⟨min s q, by omega⟩
  action p i v := ⟨lookup (T 0) (p, i, v), toMove (lookup (T 1) (p, i, v)), fun j => lookup (T 2) ((p, i, v), j),
    fun j => toMove (lookup (T 3) ((p, i, v), j)), lookup (T 4) (p, i, v)⟩

theorem ptime_action {q k s : α → ℕ} {T : α → ℕ → List Tree} (hq : PTime e q) (hk : PTime e k)
    (hT : ∀ i, PTime e fun a => T a i) {v : ∀ a, Fin (q a + 1) × Option Bool × (Fin (k a) → Option Bool)} (hv : PTime e v) :
    PTime e fun a => ((machine (q a) (k a) (s a) (T a)).action (v a).1 (v a).2.1 (v a).2.2).data :=
  (ptime_lookup (.fin hq.succ) (hT 0) hv).pair <|
  (PTime.app (fun _ o => (toMove o).offset) _ (.const _) (ptime_lookup (.const Bool) (hT 1) hv)).pair <|
  .pair (.lam (.fin hk) (ptime_lookup (.const Bool) (hT 2).weaken (hv.weaken.pair .var))) <|
  .pair (.lam (.fin hk) (PTime.app (fun _ o => (toMove o).offset) _ (.const _)
    (ptime_lookup (.const Bool) (hT 3).weaken (hv.weaken.pair .var))))
  (PTime.app (fun _ (o : Option Bool) => o.toList) _ (.const _) (ptime_lookup (.const Bool) (hT 4) hv))

theorem uMachine {q k s : α → ℕ} {T : α → ℕ → List Tree} (hq : PTime e q) (hk : PTime e k) (hs : PTime e s)
    (hT : ∀ i, PTime e fun a => T a i) : UMachine e fun a => machine (q a) (k a) (s a) (T a) := by
  refine ⟨hq.succ, hk, (hs.minNat hq).finMk, ?_⟩
  have rest : PTime (ext e fun a => (machine (q a) (k a) (s a) (T a)).View) fun p => p.2.2 := PTime.var.snd
  refine PTime.optionCases (β := fun p : Σ a, (machine (q a) (k a) (s a) (T a)).View => Fin (q p.1 + 1))
    (f := fun p o => ((machine (q p.1) (k p.1) (s p.1) (T p.1)).totalAction (o, p.2.2)).data) (o := fun p => p.2.1)
    PTime.var.fst ?_ ?_
  · exact .pair .none ((PTime.const (0 : ℤ)).pair ((rest.snd :).pair
      (.pair (.lam (.fin hk.weaken) (.const (0 : ℤ))) (.const []))))
  · exact ptime_action (α := Σ p : Σ a, (machine (q a) (k a) (s a) (T a)).View, Fin (q p.1 + 1)) (s := fun p => s p.1.1)
      (T := fun p => T p.1.1) (v := fun p => (p.2, p.1.2.2)) hq.weaken.weaken hk.weaken.weaken (fun i => (hT i).weaken.weaken)
      (PTime.var.pair rest.weaken)

end Description

open Description

/-- The machine that a string describes. -/
def ofString (w : List Bool) : TuringMachine :=
  machine ((rows w).getD 5 []).length ((rows w).getD 6 []).length ((rows w).getD 7 []).length fun i => (rows w).getD i []

/-- Every machine has a description, which may be followed by any string. -/
theorem exists_description (M : TuringMachine) : ∃ d : List Bool, ∀ w, ofString (d ++ w) = M := by
  obtain ⟨_ | q, k, s, δ⟩ := M
  · exact s.elim0
  let a (v : Fin (q + 1) × Option Bool × (Fin k → Option Bool)) := δ v.1 v.2.1 v.2.2
  let d : List (List Tree) := [graph fun v => (a v).next, graph fun v => ofMove (a v).inputMove,
    graph fun v : _ × _ => (a v.1).write v.2, graph fun v : _ × _ => ofMove ((a v.1).move v.2), graph fun v => (a v).print,
    .replicate q .nil, .replicate k .nil, .replicate s .nil]
  refine ⟨encode d, fun w => ?_⟩
  rw [ofString, rows_encode, show (d.getD 5 []).length = q from List.length_replicate,
    show (d.getD 6 []).length = k from List.length_replicate, show (d.getD 7 []).length = s from List.length_replicate]
  refine congrArg₂ (TuringMachine.mk (q + 1) k) (Fin.ext (min_eq_left (Nat.le_of_lt_succ s.2))) ?_
  funext p i v
  simp only [d, List.getD_cons_zero, List.getD_cons_succ, lookup_graph, toMove_ofMove]
  rfl

theorem uMachine_ofString {w : α → List Bool} (hw : PTime e w) : UMachine e fun a => ofString (w a) :=
  have all : PTime e fun a => rows (w a) := (PTree.parse hw).fst.congr fun _ => enc_rows _
  have row (i : ℕ) : PTime e fun a => (rows (w a)).getD i [] := by ptime
  uMachine (row 5).length (row 6).length (row 7).length row

/-- **The universal machine.** -/
@[ptime] theorem ptime_ofString_result {w : α → List Bool} (hw : PTime e w) (hx : PTime e x) (ht : PTime e t) :
    PTime e fun a => (ofString (w a)).result (x a) (t a) := (uMachine_ofString hw).result hx ht

end Complexity.TuringMachine
