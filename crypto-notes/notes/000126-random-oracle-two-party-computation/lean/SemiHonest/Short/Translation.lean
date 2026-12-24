import SemiHonest.Short.Imitation
import SemiHonest.Short.NormalForm
import SemiHonest.NoOracle.Rectangles
import SemiHonest.NoOracle.Rules

/-!
# From a protocol to its normal form, and from the imitation back to a protocol

The inputs of both parties are indexed by one type `I`, through maps `inA` and `inB`. Each party has a tape for Alice and a tape
for Bob, and uses its own.
-/

noncomputable section
namespace SemiHonest.Protocol
open Classical Cryptography Finset Short

variable {X Y OA OB I : Type} (P : Protocol X Y OA OB) [Nonempty P.Message] (inA : I → X) (inB : I → Y) (c : Params)

/-- One bit of the oracle. -/
abbrev Bit := P.Point × Fin P.width

abbrev Tapes := P.alice.Tape × P.bob.Tape

def normalForm : Setting P.Bit I P.Tapes P.Message where
  next s h := bitwise <|
    if h.length % 2 = 0 then P.alice.round (inA s.1) s.2.1 h P.messages else P.bob.round (inB s.1) s.2.2 h P.messages
  tape := P.alice.tape.prod P.bob.tape
  params := c

section
variable (a b : I × P.Tapes) (H : P.Bit → Bool)

theorem history_normalForm {n : ℕ} (le : n ≤ P.messages) :
    (P.normalForm inA inB c).history false a b H n = P.history H.curry (inA a.1) a.2.1 (inB b.1) b.2.2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Conversation.history, ih (by omega), history]
    by_cases even : n % 2 = 0 <;>
      simp [normalForm, bitwise_spec, speaker_eq_false, even, Party.run_round, Nat.lt_of_succ_le le, -Nat.mod_two_not_eq_zero]

theorem mem_queries_normalForm {h : List P.Message} (long : P.messages < h.length) (z : P.Bit) :
    (z ∈ (P.normalForm inA inB c).queries false a h H ↔
      z.1 ∈ P.alice.asked 0 (inA a.1) a.2.1 (P.alice.heard 0 (inA a.1) a.2.1 h H.curry P.messages) H.curry) ∧
    (z ∈ (P.normalForm inA inB c).queries true a h H ↔
      z.1 ∈ P.bob.asked 1 (inB a.1) a.2.2 (P.bob.heard 1 (inB a.1) a.2.2 h H.curry P.messages) H.curry) := by
  constructor <;>
  · rw [← Party.exists_round_iff _ _ _ _ P.messages_pos long (by omega), Conversation.mem_queries]
    refine exists_congr fun n => and_congr_right fun lt => ?_
    obtain e | e := Nat.mod_two_eq_zero_or_one n <;> simp [normalForm, bitwise_spec, speaker, Nat.min_eq_left lt.le, e]

theorem normalForm_queriesAtMost {k w : ℕ} (few : P.QueriesAtMost k) (narrow : P.width ≤ w) :
    (P.normalForm inA inB c).QueriesAtMost (k * w) := fun i a h H => by
  let more := List.replicate (P.messages + 1) (Classical.arbitrary P.Message)
  have long : P.messages < (h ++ more).length := by simp [more]; omega
  have count {s : Finset P.Bit} {l : List P.Point} (e : ∀ z, z ∈ s ↔ z.1 ∈ l) (few : Nat.card {z // z ∈ l} ≤ k) :
      #s ≤ k * w := by
    rw [Nat.subtype_card l.toFinset fun _ => List.mem_toFinset] at few
    rw [show s = l.toFinset ×ˢ univ by ext z; simp [e], card_product, card_fin]
    gcongr
  grw [Conversation.queries_subset_append _ i a h H more]
  cases i
  · exact count (fun z => (P.mem_queries_normalForm inA inB c a H long z).1)
      ((few _ _ (Party.length_heard _ _ _ _ P.messages_pos long)).1 _ _)
  · exact count (fun z => (P.mem_queries_normalForm inA inB c a H long z).2)
      ((few _ _ (Party.length_heard _ _ _ _ P.messages_pos long)).2 _ _)

omit [Nonempty P.Message] in
/-- In a real execution both parties compute their outputs from the true transcript. -/
theorem heard_history (H : P.Oracle) (x r y s) (m : P.Message) :
    P.alice.heard 0 x r (P.history H x r y s P.messages ++ [m]) H P.messages = P.history H x r y s P.messages ∧
    P.bob.heard 1 y s (P.history H x r y s P.messages ++ [m]) H P.messages = P.history H x r y s P.messages := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 P.messages_pos
  have last : (P.history H x r y s (n + 1) ++ [m]).take (n + 1) = P.history H x r y s (n + 1) := List.take_left' (by simp)
  have before : (P.history H x r y s (n + 1) ++ [m]).take n = P.history H x r y s n := by
    rw [history, List.append_assoc]; exact List.take_left' (by simp)
  simp only [Party.heard, e, Nat.add_sub_cancel, last, before]
  obtain e | e := Nat.mod_two_eq_zero_or_one n <;> simp [history, e]

end

/-- An oracle with the answers that a view of the normal form records. -/
def recalled (u : View P.Bit I P.Tapes) : P.Oracle := fun z j => (u.2 (z, j)).getD false

/-- The views in the protocol that go with two views of its normal form. -/
def views (t : Augmented P.Bit P.Message) (u v : View P.Bit I P.Tapes) : P.alice.View × P.bob.View :=
  (P.alice.view 0 (inA u.1.1) u.1.2.1 (t.map Prod.fst) (P.recalled u),
    P.bob.view 1 (inB v.1.1) v.1.2.2 (t.map Prod.fst) (P.recalled v))

variable [Fintype P.Bit] [Fintype P.Tapes] [Fintype I] [Nonempty I]

theorem overheard_normalForm (x : Bool → I) :
    (((P.normalForm inA inB c).overheard x P.messages).map fun o => (o.1, P.views inA inB o.1 o.2.1 o.2.2)) =
      (P.execute (inA (x false)) (inB (x true))).bind fun e =>
        ((P.normalForm inA inB c).eve e.oracle.uncurry e.transcript).map fun t => (t, e.viewA, e.viewB) := by
  have each (a b : I × P.Tapes) (H : P.Bit → Bool) (t)
      (mem : t ∈ ((P.normalForm inA inB c).eve H (P.history H.curry (inA a.1) a.2.1 (inB b.1) b.2.2 P.messages)).support) :
      P.views inA inB t (((P.normalForm inA inB c).state t).finalView false (a, H))
        (((P.normalForm inA inB c).state t).finalView true (b, H)) =
      (P.alice.view 0 (inA a.1) a.2.1 (P.history H.curry (inA a.1) a.2.1 (inB b.1) b.2.2 P.messages) H.curry,
        P.bob.view 1 (inB b.1) b.2.2 (P.history H.curry (inA a.1) a.2.1 (inB b.1) b.2.2 P.messages) H.curry) := by
    have messages := Setting.messages_of_mem_eve _ mem
    rw [views, messages]
    refine Prod.ext (Party.view_congr _ _ _ _ _ _ fun z hz => ?_) (Party.view_congr _ _ _ _ _ _ fun z hz => ?_) <;>
    · funext j
      refine congrArg (Option.getD · false) (ite_eq_left ?_ : Table.of H _ (z, j) = some (H (z, j)))
      simp only [State.extended, State.queries, State.read, Setting.history_state, messages]
      simp only [P.mem_queries_normalForm inA inB c _ H (h := P.history _ _ _ _ _ P.messages ++ [_]) (by simp), heard_history]
      exact hz
  ext φ
  simp only [Setting.overheard, execute, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_map, Law.ex_pure,
    P.history_normalForm inA inB c _ _ _ le_rfl]
  let g (r s) (H : P.Bit → Bool) : ℝ :=
    let h := P.history H.curry (inA (x false)) r (inB (x true)) s P.messages
    ((P.normalForm inA inB c).eve H h).ex fun t =>
      φ (t, P.alice.view 0 (inA (x false)) r h H.curry, P.bob.view 1 (inB (x true)) s h H.curry)
  trans (P.alice.tape.prod P.bob.tape).ex fun r => (P.alice.tape.prod P.bob.tape).ex fun s => (unif _).ex (g r.1 s.2)
  · exact Law.ex_congr _ fun r => Law.ex_congr _ fun s => Law.ex_congr _ fun H => Law.ex_congr_support _ fun t mem =>
      congrArg (fun o => φ (t, o)) (each (x false, r) (x true, s) H t mem)
  trans (unif _).ex fun H => P.alice.tape.ex fun r => P.bob.tape.ex fun s => g r s H
  · simp only [Law.ex_prod, Law.ex_const]
    exact (Law.ex_congr _ fun r => Law.ex_comm _ _ (g r)).trans (Law.ex_comm _ _ _)
  · rw [← ex_unif_equiv (Equiv.curry P.Point (Fin P.width) Bool)]
    rfl

instance {Z : Type} [Finite Z] : Finite (Notes Z) :=
  .of_injective (fun τ : Notes Z => (τ.table, τ.group, τ.banned)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by simpa using e

variable [Finite X] [Finite Y] (nameA : X → I) (nameB : Y → I)

/-- **The imitation** of a protocol. Each party ends by making up a view. -/
@[reducible] def imitator : Protocol X Y P.alice.View P.bob.View :=
  let st := (P.normalForm inA inB c).state
  .ofRules P.messages P.messages_pos (fun x t => (st t).imitate (nameA x)) (fun y t => (st t).imitate (nameB y))
    (fun x t => ((st t).makeUp false (nameA x)).map fun w =>
      P.alice.view 0 (inA w.1.1) w.1.2.1 (t.map Prod.fst) (P.recalled ((st t).finalView false w)))
    (fun y t => ((st t).makeUp true (nameB y)).map fun w =>
      P.bob.view 1 (inB w.1.1) w.1.2.2 (t.map Prod.fst) (P.recalled ((st t).finalView true w)))

theorem execute_imitator (x : X) (y : Y) :
    (((P.imitator inA inB c nameA nameB).execute x y).map fun e => (e.transcript, e.outputs)) =
      ((P.normalForm inA inB c).imitated (cond · (nameB y) (nameA x)) P.messages).map fun o =>
        (o.1, P.views inA inB o.1 o.2.1 o.2.2) := by
  have (n : _) : talk (fun t => ((P.normalForm inA inB c).state t).imitate (nameA x))
      (fun t => ((P.normalForm inA inB c).state t).imitate (nameB y)) n =
      (P.normalForm inA inB c).imitation (cond · (nameB y) (nameA x)) n := by
    induction n with
    | zero => rfl
    | succ n ih => obtain e | e := Nat.mod_two_eq_zero_or_one n <;> simp [talk, Setting.imitation, ih, speaker, e]
  refine (execute_ofRules ..).trans ?_
  rw [this]
  rfl

end SemiHonest.Protocol
