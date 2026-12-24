import EvaluationWithoutOT.Attacks.OneQueryAtATime
import EvaluationWithoutOT.Attacks.Independence

/-!
# Records for protocols

Every protocol can be run as a dialogue, so a record for dialogues gives one for protocols. It makes independent any two
values `f alice` and `f bob` that the parties can compute from their views with a few more queries.
-/

noncomputable section
namespace EvaluationWithoutOT
open Cryptography (QueryAlg)

variable {Q R V M X Z : Type} {μ : Law (Q → R)} {ok ok' all : Set Q} {t q : ℕ}

theorem HasGrowingRecord.final (h : HasGrowingRecord μ ok t ok' q) : HasFinalRecord μ ok t ok' q := by
  intro V M D hD i hi
  obtain ⟨Z, eve, _, cheap, -, indep⟩ := h V M D hD
  exact ⟨Z, .pure eve, by simpa using cheap, indep i hi⟩

theorem HasFinalRecord.insider (h : HasFinalRecord μ ok t ok' q) : HasInsiderRecord μ ok t ok' q := by
  intro V M D hD i hi
  obtain ⟨Z, eve, cheap, ideal, indep, close⟩ := h V M D hD i hi
  refine ⟨Z, ideal, indep, fun _ => ⟨eve.map fun e l _ => e l, fun a ha l _ => ?_, close⟩⟩
  obtain ⟨e, he, rfl⟩ := Law.mem_support_map.1 ha
  exact cheap e he l

namespace Dialogue
variable (D : Dialogue Q R V M)

private theorem earlier_messages (O : Q → R) (v : V × V) {i j : ℕ} (le : i ≤ j) :
    (D.run O v j).messages.take i = (D.run O v i).messages := by
  induction le with
  | refl => exact List.take_of_length_le (D.length_messages ..).le
  | step le ih => exact (List.take_append_of_le_length (by rwa [length_messages])).trans ih

/-- A party can find its own queries again, from its initial memory and the messages. -/
private theorem exists_recall (hD : D.AsksOnly ok) (p : Party) (i : ℕ) :
    ∃ f : V → List M → (Q → R) → V × List Q, (∀ v l, Queryable ok i (f v l)) ∧
      ∀ O v, f (side v p) (D.run O v i).messages O = ((D.run O v i).memory p, (D.run O v i).asked p) := by
  induction i with
  | zero => exact ⟨fun v _ _ => (v, []), fun _ _ => .const _, fun _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨f, cheap, right⟩ := ih
    refine ⟨_, fun v l => (cheap v l.dropLast).bind fun x => (Queryable.query (hD l.dropLast x.1)).map fun r =>
      if p = D.mover i then (D.learn l.dropLast x.1 r, D.ask l.dropLast x.1 :: x.2) else x, fun O v => ?_⟩
    simp only [run, move, List.dropLast_concat, right, length_messages]
    by_cases e : p = D.mover i <;> simp [e]

end Dialogue

/-! ## A protocol as a dialogue -/

/-- The joint law of a record, made from the view of `p`, and of the two values `f` after `k` messages. The oracle is
drawn from `μ`, and the secrets from `α` and `β`. -/
def QueryProtocol.outcome (π : QueryProtocol Q R Bool) (μ : Law (Q → R)) (α β : Law Secret)
    (f : Party → View → (Q → R) → X) (k : ℕ) (p : Party) (record : View → (Q → R) → Z) : Law (Z × X × X) :=
  (μ.prod (α.prod β)).map fun ω =>
    let view (p : Party) := (π.run ω.1).view ω.2 p k
    (record (view p) ω.1, f alice (view alice) ω.1, f bob (view bob) ω.1)

/-- Enough moves to run a protocol of size `t`, and to make the error `1 / (moves t + 1)` harmless. -/
def moves (t : ℕ) : ℕ := 1000 * (t + 1) ^ 2

theorem le_moves (t : ℕ) : 1000 * (t * t + t + 1) ≤ moves t := by unfold moves; nlinarith

theorem record_error_le {n : ℕ} (le : n ≤ t) : 1 / (moves t + 1 : ℝ) ≤ 1 / (1000 * (n + 1)) := by
  gcongr
  norm_cast
  grind [le_moves t]

variable {π : QueryProtocol Q R Bool} {f : Party → View → (Q → R) → X}

/-- After `time k` moves, the dialogue `D` has got as far as the protocol after `k` messages. -/
structure AsDialogue (π : QueryProtocol Q R Bool) (ok : Set Q) (t : ℕ) (α β : Law Secret)
    (f : Party → View → (Q → R) → X) where
  {V M : Type}
  D : Dialogue Q R V M
  time : ℕ → ℕ
  /-- A party's initial memory. -/
  init : Party → Secret → V
  /-- The messages of the dialogue, from those of the protocol. -/
  pad : List BitString → List M
  /-- The value `f`, from a party's memory. -/
  read : V → X
  asksOnly : D.AsksOnly ok
  time_mono : Monotone time
  time_le : ∀ k ≤ π.rounds, time k ≤ moves t
  start : ∀ p, D.start p = (side (α, β) p).map (init p)
  messages : ∀ O r k, (D.run O (init alice r.1, init bob r.2) (time k)).messages = pad ((π.run O).history r k)
  memory : ∀ O r k p, read ((D.run O (init alice r.1, init bob r.2) (time k)).memory p) = f p ((π.run O).view r p k) O

open OneQueryAtATime in
/-- Every protocol can be run as a dialogue. -/
theorem QueryProtocol.Within.asDialogue [Inhabited X] (h : π.Within ok t) (ne : ok.Nonempty) (α β : Law Secret)
    (hf : ∀ p v, Queryable ok (4 * t) (f p v)) : Nonempty (AsDialogue π ok t α β f) := by
  obtain ⟨dummy, allowed⟩ := ne
  -- In each round, both parties compute their next message and their value `f`, with `n` queries.
  obtain ⟨n, hn⟩ : ∃ n, n = 5 * t + 1 := ⟨_, rfl⟩
  choose work cheap right using fun p v => ((h.next p v).pair (hf p v)).of_le (n := n) (by omega)
  let init (p : Party) (s : Secret) : Memory Q R BitString X := ⟨fun l => work p ⟨s.1, s.2, l⟩, none, false⟩
  let start (p : Party) := (side (α, β) p).map (init p)
  have spec (O : Q → R) (r : Secret × Secret) :=
    run_spec (ok := ok) (d := dummy) (n := n) (start := start) (O := O) (v := (init alice r.1, init bob r.2))
      (goal := fun p l => ((π.run O).next p ⟨(side r p).1, (side r p).2, l⟩, f p ⟨(side r p).1, (side r p).2, l⟩ O))
      (history := (π.run O).history r) (by omega) (fun p l => by cases p <;> exact ⟨cheap _ _, right _ _ O⟩) rfl
      fun k => by rw [Protocol.length_history]; rfl
  exact Nonempty.intro
    { D := dialogue ok dummy n start
      time := fun k => k * (2 * n + 1) + 2 * n
      init := init
      pad := fun l => padded n l (2 * n)
      read := fun v => (v.latest.getD default).2
      asksOnly := asksOnly allowed
      time_mono := fun _ _ le => by dsimp only; gcongr
      time_le := fun k hk => by grw [hk, h.rounds, hn, moves]; nlinarith
      start := fun _ => rfl
      messages := fun O r k => (spec O r k).1
      memory := fun O r k p => congrArg (fun x => (Option.getD x default).2) ((spec O r k).2 p) }

theorem AsDialogue.outcome {α β : Law Secret} (S : AsDialogue π ok t α β f) (k : ℕ) (p : Party)
    {ofState : Dialogue.State Q S.V S.M → (Q → R) → Z} {record : View → (Q → R) → Z}
    (same : ∀ O r,
      ofState (S.D.run O (S.init alice r.1, S.init bob r.2) (S.time k)) O = record ((π.run O).view r p k) O) :
    (S.D.outcome μ (S.time k) ofState).map (fun x => (x.1, S.read x.2.1, S.read x.2.2)) =
      π.outcome μ α β f k p record :=
  Law.ext' fun φ => by
    simp only [Dialogue.outcome, QueryProtocol.outcome, Dialogue.starts, S.start, Law.ex_map, Law.ex_bind, Law.ex_prod,
      ← same, ← S.memory]
    rfl

/-! ## The three kinds of record, for a protocol -/

variable [Inhabited X] (hπ : π.Within ok t) (ne : ok.Nonempty) (α β : Law Secret)
  (hf : ∀ p v, Queryable ok (4 * t) (f p v))
include hπ ne hf

/-- Eve has a record after each message, and it determines her earlier ones. -/
theorem HasGrowingRecord.protocol (h : HasGrowingRecord μ ok (moves t) ok' q) :
    ∃ (Z : Type) (eve : List BitString → (Q → R) → Z) (earlier : ℕ → Z → Z), (∀ l, Queryable ok' q (eve l)) ∧
      (∀ O r, ∀ k ≤ π.rounds, ∀ j ≤ k, earlier j (eve ((π.run O).history r k) O) = eve ((π.run O).history r j) O) ∧
      ∀ k ≤ π.rounds, NearlyIndepGiven (1 / (moves t + 1)) (π.outcome μ α β f k bob fun v => eve v.messages) := by
  obtain ⟨S⟩ := hπ.asDialogue ne α β hf
  obtain ⟨Z, eve, earlier, cheap, grows, indep⟩ := h _ _ S.D S.asksOnly
  refine ⟨Z, fun l O => (eve (S.pad l)).run O, fun j => earlier (S.time j), fun l => .run (cheap _),
    fun O r k hk j hj => ?_, fun k hk => ?_⟩
  · simp only [← S.messages]
    rw [grows _ _ _ (by rw [Dialogue.length_messages]; exact S.time_le k hk),
      S.D.earlier_messages _ _ (S.time_mono hj)]
  · rw [← S.outcome k bob (ofState := fun s O => (eve s.messages).run O) fun O r => by simp only [S.messages]; rfl]
    exact (indep _ (S.time_le k hk)).map _ _

/-- Eve, who may have coins, makes a record from the whole transcript. -/
theorem HasFinalRecord.protocol (h : HasFinalRecord μ ok (moves t) ok' q) :
    ∃ (Z : Type) (eve : Law (List BitString → (Q → R) → Z)), (∀ e ∈ eve.support, ∀ l, Queryable ok' q (e l)) ∧
      NearlyIndepGiven (1 / (moves t + 1))
        (eve.bind fun e => π.outcome μ α β f π.rounds bob fun v => e v.messages) := by
  obtain ⟨S⟩ := hπ.asDialogue ne α β hf
  obtain ⟨Z, eve, cheap, indep⟩ := h _ _ S.D S.asksOnly _ (S.time_le _ le_rfl)
  refine ⟨Z, eve.map fun e l O => (e (S.pad l)).run O, fun _ h l => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Law.mem_support_map.1 h
    exact .run (cheap e he _)
  · refine Eq.subst ?_ (indep.map S.read S.read)
    rw [Law.bind_map, Law.map_bind]
    exact eve.bind_congr fun e => S.outcome _ _ fun O r => by simp only [S.messages]; rfl

/-- Either party makes a record from its view, after running its own side again to find its queries. -/
theorem HasInsiderRecord.protocol (h : HasInsiderRecord μ ok (moves t) ok' q) (sub : ok ⊆ all) (sub' : ok' ⊆ all) :
    ∃ (Z : Type) (ideal : Law (Z × X × X)), IndepGiven ideal ∧ ∀ p,
      ∃ A : Law (View → (Q → R) → Z), (∀ a ∈ A.support, ∀ v, Queryable all (moves t + q) (a v)) ∧
        Close (1 / (moves t + 1)) (A.bind (π.outcome μ α β f π.rounds p)) ideal := by
  obtain ⟨S⟩ := hπ.asDialogue ne α β hf
  obtain ⟨Z, ideal, indep, insiders⟩ := h _ _ S.D S.asksOnly _ (S.time_le _ le_rfl)
  refine ⟨Z, _, indep.map S.read S.read, fun p => ?_⟩
  obtain ⟨A, cheap, close⟩ := insiders p
  obtain ⟨again, few, right⟩ := S.D.exists_recall S.asksOnly p (S.time π.rounds)
  refine ⟨A.map fun a v O => (a (S.pad v.messages) (again (S.init p (v.input, v.tape)) (S.pad v.messages) O).2).run O,
    fun _ h v => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Law.mem_support_map.1 h
    exact ((few _ _).mono sub (S.time_le _ le_rfl)).bind fun x => (Queryable.run (cheap a ha _ x.2)).mono sub' le_rfl
  · refine Eq.subst (motive := (Close _ · _)) ?_ (close.map fun x => (x.1, S.read x.2.1, S.read x.2.2))
    rw [Law.bind_map, Law.map_bind]
    refine A.bind_congr fun a => S.outcome _ _ fun O r => ?_
    have own : side (S.init alice r.1, S.init bob r.2) p = S.init p (side r p) := by cases p <;> rfl
    have recalled := right O (S.init alice r.1, S.init bob r.2)
    rw [own, S.messages] at recalled
    simp only [Protocol.view, recalled, S.messages]

end EvaluationWithoutOT
