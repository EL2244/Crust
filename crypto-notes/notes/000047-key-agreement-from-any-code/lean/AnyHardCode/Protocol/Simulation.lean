import AnyHardCode.Protocol.Run

/-! # The same sessions without relays

A relay is distributed exactly as a request of some kind, so everything after the first message can be drawn from the views of
the attempts and the encrypted key. This is the first step in the proof of Lemma 9.2, and it is Lemma 14.3. -/

noncomputable section
namespace AnyHardCode.Run
open Complexity

variable {m K : ℕ} {D M Q R ι A B : Type} [Finite ι] (S : Staircase m D M Q R) (T : Attempt m ι A B)

/-- A message of either party. -/
abbrev Message (m K : ℕ) (ι D Q R : Type) : Type := FromAlice m K ι D R ⊕ FromBob m K ι Q

abbrev Message.alice (x : FromAlice m K ι D R) : Message m K ι D Q R := .inl x
abbrev Message.bob (x : FromBob m K ι Q) : Message m K ι D Q R := .inr x

section
variable (views : Fin K → Attempt.View m ι) (c : Fin K → Option F2)

/-- The two messages of round `j`, drawn from the views. -/
def round (j : Fin m) : Law (List (Message m K ι D Q R)) :=
  (inEach fun k i => S.exchange j ((views k).kind j i) ((views k).secret j i)).map fun x =>
    [.bob (.requests j fun s => (x s).1), .alice (.replies j fun s => (x s).2)]

/-- The last three messages, when the encrypted key is `c`. -/
def closing : List (Message m K ι D Q R) :=
  [.bob (.announcements fun k => (views k).announced), .alice (.decisions fun k => (views k).kept), .bob (.encrypted c)]

/-- All the messages from round `j` on. -/
def fromRound (j : ℕ) : Law (List (Message m K ι D Q R)) :=
  (((List.finRange m).drop j).flatMapM (round S views)).map (· ++ closing views c)

theorem fromRound_bottom : fromRound S views c m = .pure (closing views c) := by
  simp [fromRound, List.drop_of_length_le]

theorem fromRound_step (j : Fin m) :
    fromRound S views c j = (round S views j).bind fun l => (fromRound S views c (j + 1)).map (l ++ ·) := by
  rw [fromRound, List.drop_eq_getElem_cons (by simp), List.flatMapM_cons]
  simp [fromRound, Law.bind_pure_comp]

/-- The rounds may as well be drawn all at once. -/
theorem fromRound_zero :
    fromRound S views c 0 = (Law.pi (round S views)).map fun l => (List.ofFn l).flatten ++ closing views c := by
  suffices all : ∀ {n} (f : Fin n → Fin m),
      (List.ofFn f).flatMapM (round S views) = (Law.pi fun j => round S views (f j)).map fun l => (List.ofFn l).flatten from
    congrArg (Law.map · (· ++ closing views c)) (all id)
  intro n f
  induction n with
  | zero => simp
  | succ n ih => simp [Law.pi_finCons, ih, Law.bind_pure_comp]

end

/-- A session in which the first message is drawn by `tops` from the secrets at the top, and the others from the views. -/
def session (tops : (Fin K × ι → F2) → Law (Fin K × ι → D)) : Law (Session (Message m K ι D Q R)) := do
  let key ← unif F2
  let w ← T.plans.iid (Fin K)
  let first ← tops fun (k, i) => T.secret (w k).1 0 i
  let rest ← fromRound S (T.view ∘ w) (T.encrypt key ∘ w) 0
  return (.alice (.tops first) :: rest, T.decrypt (Prod.fst ∘ w) (T.encrypt key ∘ w), key)

omit [Finite ι] in
/-- A move and its reply are distributed as an exchange of the same kind, in which the secret matters only if the request
is real. -/
theorem request_reply {j : ℕ} {held : ι → D} {move : Move ι} {v : ι → F2}
    (holds : ∀ u i, move = .relay u i → S.Holds j (v i) (held i)) (s : F2) :
    S.exchange j (move.kind v) (move.kind v * s) =
      (request S j held move).bind fun r => (S.reply s r.2).map fun y => (r.2, y) := by
  have real (u : F2) : S.exchange j u (u * s) = S.exchange j u s := by
    rcases F2.eq_zero_or_one u with rfl | rfl
    · exact Law.bind_congr_support _ fun r hr => by rw [zero_mul, S.hide hr s]
    · rw [one_mul]
  rw [real]
  match move with
  | .ask u => rfl
  | .relay u i => simp [request, Staircase.exchange, S.relay_eq (holds u i rfl)]

variable (key : F2) (w : Fin K → A × B)

/-- Bob holds line `j`, with Alice's secret, in each copy from which he is about to relay. -/
def Ready (j : ℕ) (held : Fin K × ι → D) : Prop :=
  ∀ k i u i', T.move (w k).2 j i = .relay u i' → S.Holds j (T.secret (w k).1 j i') (held (k, i'))

/-- The real session from Bob's turn at line `j` on. -/
def below (j : ℕ) (held : Fin K × ι → D) : Law (Session (Message m K ι D Q R)) :=
  (speak S T key (Prod.snd ∘ w) j held).bind fun (memory, said) =>
    ((conversation K S T).rest (Prod.fst ∘ w) (m - j + 1) (memory, said)).map fun (rest, keys) => (.bob said :: rest, keys)

variable {S T w}

theorem below_bottom {held : Fin K × ι → D} (ready : Ready S T w m held) : below S T key w m held =
    .pure (closing (T.view ∘ w) (T.encrypt key ∘ w), T.decrypt (Prod.fst ∘ w) (T.encrypt key ∘ w), key) := by
  have read (k i) : ((T.move (w k).2 m i).kind fun i => S.bottom (held (k, i))) = T.kinds (w k) m i := by
    rw [Attempt.kinds]
    match move : T.move (w k).2 m i with
    | .ask _ => rfl
    | .relay u i' => exact congrArg (u + ·) (S.bottom_eq (ready k i u i' move))
  simp only [below, speak, dite_eq_right (lt_irrefl m), Function.comp_apply, read, Nat.sub_self]
  rfl

theorem below_step {j : Fin m} {held : Fin K × ι → D} (ready : Ready S T w j held) {μ}
    (next : ∀ held', Ready S T w (j + 1) held' → below S T key w (j + 1) held' = μ) :
    below S T key w j held = (round S (T.view ∘ w) j).bind fun l => μ.map fun (rest, keys) => (l ++ rest, keys) := by
  let requests := inEach fun k i => request S j (held.curry k) (T.move (w k).2 j i)
  let replies (r : Fin K × ι → Option M × Q) := inEach fun k i => S.reply (T.secret (w k).1 (j + 1) i) (r (k, i)).2
  let after (r : Fin K × ι → Option M × Q) (y) : Session (Message m K ι D Q R) → Session (Message m K ι D Q R) :=
    fun (rest, keys) => (.bob (.requests j fun s => (r s).2) :: .alice (.replies j y) :: rest, keys)
  calc below S T key w j held
      = requests.bind fun r => (replies r).bind fun y =>
          (Law.pi fun s => receive S (r s).1 (y s)).bind fun held' => (below S T key w (j + 1) held').map (after r y) := by
        rw [below, speak, dite_eq_left j.2, show m - j = m - (j + 1) + 1 by omega]
        rfl
    -- Bob relays only from a copy in which he has just made a real request, so he holds the next line there.
    _ = requests.bind fun r => (replies r).bind fun y => μ.map (after r y) := by
        refine Law.bind_congr_support _ fun r asked => Law.bind_congr_support _ fun y replied => ?_
        refine (Law.bind_congr_support _ fun held' received => ?_).trans (Law.bind_const _ _)
        refine congrArg (Law.map · _) (next held' fun k i u i' relays => ?_)
        replace asked := Law.mem_support_pi.1 asked (k, i')
        replace replied := Law.mem_support_pi.1 replied (k, i')
        replace received := Law.mem_support_pi.1 received (k, i')
        simp only [T.legal _ j j.2 i u i' relays, request, Law.mem_support_map] at asked replied
        obtain ⟨r', asked, eq⟩ := asked
        rw [← eq] at replied received
        exact S.hold asked replied received
    -- Each relay is distributed as a request.
    _ = _ := by
        have each (k i) := request_reply S (held := held.curry k) (ready k i) (T.secret (w k).1 (j + 1) i)
        simp only [round, inEach, Function.comp_apply, Attempt.view, Attempt.kinds, each, Law.pi_bind, Law.pi_map]
        rfl

theorem below_eq {j : ℕ} (le : j ≤ m) : ∀ held, Ready S T w j held → below S T key w j held =
    (fromRound S (T.view ∘ w) (T.encrypt key ∘ w) j).map (·, T.decrypt (Prod.fst ∘ w) (T.encrypt key ∘ w), key) := by
  induction le using Nat.decreasingInduction with intro held ready
  | self => rw [below_bottom key ready, fromRound_bottom, Law.map_pure]
  | of_succ j lt ih =>
    rw [below_step (j := ⟨j, lt⟩) key ready ih, fromRound_step _ _ _ ⟨j, lt⟩]
    rfl

variable (S T) in
/-- **The conversation can be simulated from the tops, the views and the encrypted key.** -/
theorem sessions_conversation : (conversation K S T).sessions = session S T fun v => Law.pi fun s => S.top (v s) :=
  calc (conversation K S T).sessions
      = (unif F2).bind fun key => (T.plans.iid (Fin K)).bind fun w =>
          (inEach fun k i => S.top (T.secret (w k).1 0 i)).bind fun first =>
            (below S T key w 0 first).map fun (rest, keys) => (Message.alice (.tops first) :: rest, keys) := by
        simp only [Attempt.plans, Law.pi_prod, Law.map_bind, Law.prod_bind]
        rw [Law.bind_comm]
        rfl
    _ = _ := Law.bind_congr _ fun key => Law.bind_congr _ fun w => Law.bind_congr_support _ fun first h => by
        rw [below_eq key m.zero_le first fun k _ _ i _ => S.top_holds (Law.mem_support_pi.1 h (k, i))]
        rfl

end AnyHardCode.Run
