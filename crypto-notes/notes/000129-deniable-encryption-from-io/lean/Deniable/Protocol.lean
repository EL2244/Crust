import Deniable.Dealer
import Deniable.Definitions
import Deniable.States

/-!
# The protocol (Constructions 7.3 and 7.6)

The reference string holds a dealer for each party. A party runs it on its randomness to get its state, and a liar runs it
backwards on the fake state. To the coercer, an honest party's randomness looks like an explanation of its state too, so
everything follows from the protocol on states.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

/-- The protocol on states, a dealer for each party, and ways to write the reference string and the messages as strings. -/
structure Scheme (ℓ : Length) extends States ℓ where
  {crsA crsB crsLength sender receiver length₁ length₂ length₃ : Length}
  alice : Dealer (fun n (_ : Unit) => toStates.dealAlice n) crsA sender
  bob : Dealer toStates.dealBob crsB receiver
  crs : Coding (fun n => Str (crsA n) × Str (crsB n)) crsLength
  first : Coding toStates.First length₁
  second : Coding chain.Wire length₂
  third : Coding (Result ℓ) length₃

theorem Assumptions.scheme (h : Assumptions) (ℓ : Length) : Nonempty (Scheme ℓ) := by
  obtain ⟨P⟩ := h.states ℓ
  obtain ⟨_, ⟨first⟩⟩ := writable (X := P.First) fun _ => none
  obtain ⟨_, ⟨second⟩⟩ := writable (X := P.chain.Wire) fun _ => .inl 0
  obtain ⟨_, ⟨third⟩⟩ := writable (X := Result ℓ) fun _ => 0
  obtain ⟨crsA, _, ⟨alice⟩⟩ := h.dealer (fun n (_ : Unit) => P.dealAlice n) (writable fun _ => ())
  obtain ⟨crsB, _, ⟨bob⟩⟩ := h.dealer P.dealBob first.writable
  obtain ⟨_, ⟨crs⟩⟩ := writable (X := fun n => Str (crsA n) × Str (crsB n)) fun _ => 0
  exact ⟨P, alice, bob, crs, first, second, third⟩

namespace Scheme
variable {ℓ : Length} (P : Scheme ℓ) {n : ℕ}

def setup (n : ℕ) : Law (Str (P.crsLength n)) := do
  let crsA ← P.alice.setup n
  let crsB ← P.bob.setup n
  pure (P.crs.write (crsA, crsB))

def sampleAlice (crs : Str (P.crsLength n)) (s : Str (P.sender n)) : P.chain.State n :=
  P.alice.sample ((P.crs.read crs).1, (), s)

def sampleBob (crs : Str (P.crsLength n)) (μ₁ : P.First n) (r : Str (P.receiver n)) : P.BobState n :=
  P.bob.sample ((P.crs.read crs).2, μ₁, r)

def explainAlice (crs : Str (P.crsLength n)) (A : P.chain.State n) : Law (Str (P.sender n)) :=
  P.alice.explain ((P.crs.read crs).1, (), A)

def explainBob (crs : Str (P.crsLength n)) (μ₁ : P.First n) (B : P.BobState n) : Law (Str (P.receiver n)) :=
  P.bob.explain ((P.crs.read crs).2, μ₁, B)

/-- **The protocol of the paper.** -/
abbrev protocol (n : ℕ) : Protocol (ℓ n) where
  crs := P.crsLength n
  sender := P.sender n
  receiver := P.receiver n
  first := P.length₁ n
  second := P.length₂ n
  third := P.length₃ n
  setup := P.setup n
  message₁ crs s := P.first.write (firstKeys (P.sampleAlice crs s))
  message₂ crs r μ₁ := P.second.write (P.sampleBob crs (P.first.read μ₁) r).1
  message₃ crs s m μ₂ := P.third.write (P.reply (P.sampleAlice crs s) m (P.second.read μ₂))
  decrypt crs r tr := P.unmask (P.sampleBob crs (P.first.read tr.1) r).2 (P.third.read tr.2.2)
  fakeSender crs s m' tr := do
    let A ← P.fakeAlice (P.sampleAlice crs s) m' (P.second.read tr.2.1) (P.third.read tr.2.2)
    P.explainAlice crs A
  fakeReceiver crs m' tr := do
    let D ← P.fakeBob m' (P.third.read tr.2.2)
    P.explainBob crs (P.first.read tr.1) (P.second.read tr.2.1, D)

/-- All seven algorithms run in polynomial time. -/
theorem efficient : IsEfficient P.protocol := by
  refine ⟨?_, samplable_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_, efficient_iff.2 ?_,
    ppt_iff.2 ?_, ppt_iff.2 ?_⟩ <;> dsimp only <;> polytime

/-! ## The dealers -/

/-- The parties' randomness, and the states that the dealers make from it. -/
def dealt (crs : Str (P.crsLength n)) : Law (Str (P.sender n) × Str (P.receiver n) × P.chain.State n × P.BobState n) := do
  let s ← unif (Str (P.sender n))
  let r ← unif (Str (P.receiver n))
  pure (s, r, P.sampleAlice crs s, P.sampleBob crs (firstKeys (P.sampleAlice crs s)) r)

/-- True samples of the states, and explanations of them. -/
def explained (crs : Str (P.crsLength n)) : Law (Str (P.sender n) × Str (P.receiver n) × P.chain.State n × P.BobState n) := do
  let (A, B) ← P.real n
  let s ← P.explainAlice crs A
  let r ← P.explainBob crs (firstKeys A) B
  pure (s, r, A, B)

/-- **Lemma 8.3,** for the dealers. -/
theorem dealt_alike_explained :
    (fun n => do let crs ← P.setup n; let all ← P.dealt crs; pure (crs, all)) ≋
      (fun n => do let crs ← P.setup n; let all ← P.explained crs; pure (crs, all)) := by
  let bobDealt (n) (q : Str (P.crsA n) × Str (P.sender n) × P.chain.State n) : Law _ := do
    let crsB ← P.bob.setup n
    let r ← unif (Str (P.receiver n))
    pure (P.crs.write (q.1, crsB), q.2.1, r, q.2.2, P.bob.sample (crsB, firstKeys q.2.2, r))
  calc _
    _ ≋ (fun n => do
        let crsA ← P.alice.setup n; let A ← P.dealAlice n; let s ← P.alice.explain (crsA, (), A)
        bobDealt n (crsA, s, A)) :=
      (P.alice.explainable fun _ => ()).reduce bobDealt (by advice)
        (by reorder [setup, dealt, sampleAlice, sampleBob, bobDealt, Coding.read_write])
    _ ≋ (fun n => do
        let crsA ← P.alice.setup n; let A ← P.dealAlice n; let s ← P.alice.explain (crsA, (), A)
        let crsB ← P.bob.setup n; let B ← P.dealBob n (firstKeys A); let r ← P.bob.explain (crsB, firstKeys A, B)
        pure (P.crs.write (crsA, crsB), s, r, A, B)) :=
      .fix fun crsA _ => .fix fun A mem => .fix fun s _ => (P.bob.explainable fun n => firstKeys (A n)).reduce
        (fun n q => pure (P.crs.write (crsA n, q.1), s n, q.2.1, A n, q.2.2))
        (by advice [crsA, s, short_of_mem_support mem (by advice)])
    _ ≋ _ := .of_eq (by reorder [setup, explained, States.real, explainAlice, explainBob, Coding.read_write])

/-- **Lemma 8.3.** The randomness and the states look like simulated states and explanations of them. -/
theorem dealt_alike_simulated :
    (fun n => do let crs ← P.setup n; let all ← P.dealt crs; pure (crs, all)) ≋
      (fun n => do
        let crs ← P.setup n
        let (A, B) ← P.simulated n
        let s ← P.explainAlice crs A
        let r ← P.explainBob crs (firstKeys A) B
        pure (crs, s, r, A, B)) :=
  P.dealt_alike_explained.trans <| .fix fun crs _ => P.real_alike_simulated.reduce
    (fun n (A, B) => do
      let s ← P.explainAlice (crs n) A
      let r ← P.explainBob (crs n) (firstKeys A) B
      pure (crs n, s, r, A, B)) (by advice [crs])

/-- **Proposition 8.4.** -/
theorem correct : Correct P.protocol := by
  have close := P.dealt_alike_explained.pr_sub (fun _ q => P.Mismatch q.2.2.2) (by advice)
  refine (close.add P.rare_mismatch).of_le (.of_forall fun n => ?_)
  have states : ((do let crs ← P.setup n; let all ← P.explained crs; pure (crs, all) : Law _).map (·.2.2.2)) = P.real n := by
    reorder [explained]
  rw [← states, Law.pr_map, sub_add_cancel, Protocol.error, abs_of_nonneg (Law.pr_nonneg _ _), unif_prod]
  refine (P.setup n).ex_mono fun crs => (unif _).ex_mono fun s => (unif _).pr_mono
    (E' := fun r => P.Mismatch (P.sampleAlice crs s, P.sampleBob crs (firstKeys (P.sampleAlice crs s)) r))
    fun r ⟨m, wrong⟩ same => wrong ?_
  simp only [Protocol.transcript, Coding.read_write, States.unmask, States.reply, mask]
  rw [same, add_comm _ m, add_add_cancel_right]

/-! ## Deniability -/

abbrev Evidence (n : ℕ) : Type :=
  (Str (P.length₁ n) × Str (P.length₂ n) × Str (P.length₃ n)) × Str (P.sender n) × Str (P.receiver n)

/-- The evidence, computed from the parties' randomness and states without running the dealers. -/
def respond (crs : Str (P.crsLength n)) (m : Str (ℓ n)) (α β : Lie (ℓ n)) :
    Str (P.sender n) × Str (P.receiver n) × P.chain.State n × P.BobState n → Law (P.Evidence n)
  | (s, r, A, μ₂, _) => do
    let s' ← α.elim (pure s) fun m' => P.fakeAlice A m' μ₂ (P.reply A m μ₂) >>= P.explainAlice crs
    let r' ← β.elim (pure r) fun m' => P.fakeBob m' (P.reply A m μ₂) >>= fun D => P.explainBob crs (firstKeys A) (μ₂, D)
    pure ((P.first.write (firstKeys A), P.second.write μ₂, P.third.write (P.reply A m μ₂)), s', r')

/-- The evidence, when each party hands over an explanation of the state that it shows. -/
def handOver (crs : Str (P.crsLength n)) : Result ℓ n × P.chain.State n × P.BobState n → Law (P.Evidence n)
  | (μ₃, A, B) => do
    let s ← P.explainAlice crs A
    let r ← P.explainBob crs (firstKeys A) B
    pure ((P.first.write (firstKeys A), P.second.write B.1, P.third.write μ₃), s, r)

/-- The distribution `Ideal` of the paper, for a given reference string. -/
def simulator (crs : Str (P.crsLength n)) (mA mB : Str (ℓ n)) : Law (P.Evidence n) := P.ideal mA mB >>= P.handOver crs

theorem coerce_eq (crs m α β) : (P.protocol n).coerce crs m α β = P.dealt crs >>= P.respond crs m α β := by
  simp only [Protocol.coerce, Protocol.transcript, Coding.read_write]
  rfl

/-- Liar or not, each party hands over one explanation of one state. -/
theorem explained_respond (crs : Str (P.crsLength n)) (m α β) :
    P.explained crs >>= P.respond crs m α β = P.real n >>= P.shown m α β >>= P.handOver crs := by
  simp only [explained, Law.bind_eq, Law.bind_bind]
  refine Law.bind_congr _ fun (A, μ₂, D) => ?_
  have same : ∀ A' ∈ (α.elim (pure A) fun m' => P.fakeAlice A m' μ₂ (P.reply A m μ₂)).support, firstKeys A' = firstKeys A := by
    cases α
    exacts [by simp, fun _ => Chain.firstKeys_update]
  calc _
    _ = (do
        let A' ← α.elim (pure A) fun m' => P.fakeAlice A m' μ₂ (P.reply A m μ₂)
        let D' ← β.elim (pure D) fun m' => P.fakeBob m' (P.reply A m μ₂)
        let s ← P.explainAlice crs A'
        let r ← P.explainBob crs (firstKeys A) (μ₂, D')
        pure ((P.first.write (firstKeys A), P.second.write μ₂, P.third.write (P.reply A m μ₂)), s, r) : Law (P.Evidence n)) := by
      cases α <;> cases β <;> reorder [respond, Option.elim_none, Option.elim_some]
    _ = _ := .trans (Law.bind_congr_support _ fun A' mem => by rw [← same A' mem]; rfl) (Law.bind_bind ..).symm

section
variable {γ : Type} {e : γ → Tree} {n : γ → ℕ} {crs : ∀ a, Str (P.crsLength (n a))} {m m' : ∀ a, Str (ℓ (n a))}
  {α β : ∀ a, Lie (ℓ (n a))} (hn : PTime e n) (hcrs : PTime e crs)
include hn hcrs

@[ptime] theorem respond_time {q : ∀ a, Str (P.sender (n a)) × Str (P.receiver (n a)) × P.chain.State (n a) × P.BobState (n a)}
    (hm : PTime e m) (hα : PTime e α) (hβ : PTime e β) (hq : PTime e q) :
    PSample e fun a => P.respond (crs a) (m a) (α a) (β a) (q a) := by
  simp only [respond]
  polytime

@[ptime] theorem handOver_time {q : ∀ a, Result ℓ (n a) × P.chain.State (n a) × P.BobState (n a)} (hq : PTime e q) :
    PSample e fun a => P.handOver (crs a) (q a) := by
  simp only [handOver]
  polytime

end

/-- **Theorem 8.5 and Remark 8.6.** The plaintext and the lies may be computed from the reference string. -/
theorem view_alike_ideal (choose : ∀ n, Str (P.crsLength n) → Str (ℓ n) × Lie (ℓ n) × Lie (ℓ n))
    (time : ∀ᶠ e in advised, PTime (ext e fun n => Str (P.crsLength n)) fun p => choose p.1 p.2) :
    (fun n => do
      let crs ← P.setup n
      let (m, α, β) := choose n crs
      let evidence : P.Evidence n ← (P.protocol n).coerce crs m α β
      pure (crs, evidence)) ≋
    (fun n => do
      let crs ← P.setup n
      let (m, α, β) := choose n crs
      let evidence ← P.simulator crs (α.getD m) (β.getD m)
      pure (crs, evidence)) := by
  let respond (n crs all) := (P.respond crs (choose n crs).1 (choose n crs).2.1 (choose n crs).2.2 all).map (crs, ·)
  calc _
    _ ≋ (fun n => do let crs ← P.setup n; P.explained crs >>= respond n crs) :=
      P.dealt_alike_explained.reduce (fun n q => respond n q.1 q.2) (by advice [time])
        fun n => by simp only [coerce_eq]; rfl
    _ ≋ _ := .fix fun crs _ =>
      (P.shown_alike_ideal (fun n => (choose n (crs n)).1) (fun n => (choose n (crs n)).2.1) fun n => (choose n (crs n)).2.2).reduce
        (fun n shown => (P.handOver (crs n) shown).map (crs n, ·)) (by advice [crs])
        fun n => congrArg (·.map (crs n, ·)) (P.explained_respond (crs n) _ _ _)

/-- A hybrid argument extends this to many executions. -/
theorem revealsOnlyClaims : RevealsOnlyClaims P.protocol := by
  refine ⟨fun n q => P.simulator q.1 q.2.1 q.2.2, ppt_iff.2 (by dsimp only [Protocol.Evidence, Protocol.Transcript]; polytime),
    fun t choose ht size => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t' : Length, t'.toFun = t := ⟨⟨t, ht.ptime⟩, rfl⟩
  dsimp only [Protocol.Evidence, Protocol.Transcript] at choose size ⊢
  have circuit := advised_of_polySize (f := choose) (size.elim fun c h => ⟨_, ⟨c, fun _ => le_rfl⟩, h⟩)
  -- The circuit is asked for its choice in the execution number `i`.
  obtain ⟨nth, time, eq⟩ : ∃ nth : ∀ n, Str (P.crsLength n) → ℕ → Str (ℓ n) × Lie (ℓ n) × Lie (ℓ n),
      (∀ᶠ e in advised, PTime (ext e fun n => Str (P.crsLength n) × ℕ) fun p => nth p.1 p.2.1 p.2.2) ∧
      ∀ n crs i, choose n crs i = nth n crs i :=
    ⟨fun n crs i => (List.ofFn (choose n crs)).getD i (0, none, none), by advice [circuit], by simp⟩
  simp only [eq]
  exact (Alike.many t (Y := P.Evidence) (ρ := P.setup)
    (f := fun n crs i => (P.protocol n).coerce crs (nth n crs i).1 (nth n crs i).2.1 (nth n crs i).2.2)
    (g := fun n crs i => P.simulator crs ((nth n crs i).2.1.getD (nth n crs i).1) ((nth n crs i).2.2.getD (nth n crs i).1))
    (by simp only [coerce_eq]; advice [time]) (by advice [time])
    fun i short => P.view_alike_ideal (fun n crs => nth n crs (i n)) (by advice [time, short])).indistinguishable

end Scheme
end Deniable
