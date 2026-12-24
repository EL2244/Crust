import EKEX.Run.Answer
import EKEX.Run.Together

/-! # One run among the others

We follow the runs of a half-batch with their openings in sight. A run either follows its scripts, or has fixed messages,
and then it prescribes its body in every round. If the other runs leave room in the polynomials, a run that follows its scripts
can be drawn first, as if it were alone, and then be treated as fixed. -/

noncomputable section
namespace EKEX.Schedule
open Function Run
variable (S : Schedule) (r : ℕ) {p : ℕ} [Modulus p] {V : ℕ}

abbrev Scripts (p : ℕ) : Type := AliceScript p S.marked × BobScript p S.marked

/-- The messages before round `r`, and the body of that round. -/
abbrev Sent (p : ℕ) [Modulus p] : Type := S.Past p r × S.Body r p

/-- A run just after Alice's message of round `r`. -/
abbrev Stage (p : ℕ) [Modulus p] : Type := S.Sent r p × S.Opened r p

/-- A run just before that message, with what Alice is going to relay, if anything. -/
abbrev Draft (p : ℕ) [Modulus p] : Type := S.Past p r × Option (S.Body r p × S.Opened r p)

/-- The opening of a new commitment, or of a blank one. -/
def newOpening (alice : AliceScript p S.marked) : Law (S.Coord r → ZMod p) :=
  if alice.relays r then unif _ else law (opening (alice.value r))

/-- Alice's message, once the body `β` is known. -/
def complete (alice : AliceScript p S.marked) (x : S.Draft r p) (β : S.Body r p) : Law (S.Stage r p) :=
  match x.2 with
  | some y => .pure ((x.1, y.1), y.2)
  | none => (randomCode p (Fin (S.headerLength r)) 24).bind fun header =>
      (S.newOpening r alice).map fun z => ((x.1, β), S.decode r header β, z)

/-- The messages up to Bob's answer `m`. -/
def record (s : S.Stage r p) (m : S.Reply r p) : S.Past p (r + 1) := (s.1.1, (s.1.2, commit s.2.1 s.2.2), m)

def draft (σ : S.Scripts p) (s : S.Stage r p) : Law (S.Draft (r + 1) p) :=
  (S.answer r (σ.2.turn r) (σ.2.shift r) s.2).bind fun a =>
    if σ.1.relays (r + 1) then
      (S.relayed r (σ.1.value (r + 1)) a).bind fun o => (S.bodyOf (r + 1) o.1).map fun β => (S.record r s a.1, some (β, o))
    else .pure (S.record r s a.1, none)

def prescribes (x : S.Draft r p) : Option (S.Body r p) := x.2.map Prod.fst

/-- One round of a run on its own. -/
def advance (σ : S.Scripts p) (s : S.Stage r p) : Law (S.Stage (r + 1) p) :=
  singly (S.prescribes (r + 1)) (S.draft r σ s) (S.complete (r + 1) σ.1)

/-- A run on its own: it takes a uniform body wherever it prescribes none. -/
def alone (σ : S.Scripts p) : ∀ r, Law (S.Stage r p)
  | 0 => singly (S.prescribes 0) (.pure ((), none)) (S.complete 0 σ.1)
  | r + 1 => (alone σ r).bind (S.advance r σ)

/-- A run with the fixed messages `m`. -/
def fixedDraft (m : S.Sent r p) : Law (S.Draft r p) := .pure (m.1, some (m.2, ⊥, 0))

def earlier (m : S.Sent (r + 1) p) : S.Sent r p := (m.1.1, m.1.2.1.1)

def aliceOf {X : Type} (d : S.Scripts p ⊕ X) : AliceScript p S.marked := d.elim Prod.fst fun _ => ⟨fun _ => false, 0⟩

/-- A half-batch in which some runs have fixed messages. -/
def assemble (D : ℕ → ℕ) : ∀ r, (Fin V → S.Scripts p ⊕ S.Sent r p) → Law (Fin V → S.Stage r p)
  | 0, d => together (S.prescribes 0) (D 0) (fun i => (d i).elim (fun _ => .pure ((), none)) (S.fixedDraft 0))
      fun i => S.complete 0 (S.aliceOf (d i))
  | r + 1, d => (assemble D r fun i => (d i).map id (S.earlier r)).bind fun s =>
      together (S.prescribes (r + 1)) (D (r + 1)) (fun i => (d i).elim (S.draft r · (s i)) (S.fixedDraft (r + 1)))
        fun i => S.complete (r + 1) (S.aliceOf (d i))

variable {S r}

theorem sent_of_complete {alice} {x : S.Draft r p} {β} (hβ : β ∈ (ownBody (S.prescribes r x)).support) {s}
    (hs : s ∈ (S.complete r alice x β).support) : s.1 = (x.1, β) := by
  obtain ⟨past, _ | y⟩ := x
  · obtain ⟨_, -, hs⟩ := Law.mem_support_bind.1 hs
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 hs
    rfl
  · simp_all [complete, prescribes, ownBody]

theorem of_draft {σ} {s : S.Stage r p} {x} (h : x ∈ (S.draft r σ s).support) :
    (∃ m, x.1 = S.record r s m) ∧ ((S.prescribes (r + 1) x).isSome → σ.1.relays (r + 1)) := by
  obtain ⟨a, -, h⟩ := Law.mem_support_bind.1 h
  split_ifs at h with relays
  · obtain ⟨_, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 h
    exact ⟨⟨_, rfl⟩, fun _ => relays⟩
  · rw [Law.support_pure, Finset.mem_singleton] at h
    exact h ▸ ⟨⟨_, rfl⟩, nofun⟩

/-- In round `r`, fewer than `D` runs other than `i` prescribe a body. -/
def Room (S : Schedule) {X : Type} (D r : ℕ) (d : Fin V → S.Scripts p ⊕ X) (i : Fin V) : Prop :=
  ∃ busy : Finset (Fin V), busy.card < D ∧ ∀ j, j ≠ i → j ∉ busy → ∃ σ, d j = .inl σ ∧ (r = 0 ∨ σ.1.relays r = false)

variable {i : Fin V} {σ : S.Scripts p}

/-- One round, in which a run with the scripts `σ` prepares `own j σ`. -/
def roundOf (S : Schedule) (r D : ℕ) (own : Fin V → S.Scripts p → Law (S.Draft r p)) (d : Fin V → S.Scripts p ⊕ S.Sent r p) :
    Law (Fin V → S.Stage r p) :=
  together (S.prescribes r) D (fun j => (d j).elim (own j) (S.fixedDraft r)) fun j => S.complete r (S.aliceOf (d j))

theorem roundOf_isolate (hV : V ≤ p * p) {D : ℕ} {own own' : Fin V → S.Scripts p → Law (S.Draft r p)} {d : Fin V → S.Scripts p ⊕ S.Sent r p}
    (mine : d i = .inl σ) (room : S.Room D r d i) (same : ∀ j, j ≠ i → own' j = own j)
    (relays : ∀ j σ, ∀ x ∈ (own j σ).support, (S.prescribes r x).isSome → r ≠ 0 ∧ σ.1.relays r) :
    S.roundOf r D own d = (singly (S.prescribes r) (own i σ) (S.complete r σ.1)).bind fun s =>
      (S.roundOf r D own' (update d i (.inr s.1))).map (update · i s) := by
  obtain ⟨busy, few, idle⟩ := room
  rw [roundOf, together_isolate (i := i) (prepare' := fun s j => (update d i (.inr s.1) j).elim (own' j) (S.fixedDraft r))
    (complete' := fun s j => S.complete r (S.aliceOf (update d i (.inr s.1) j))) hV few]
  · simp only [mine, roundOf, aliceOf, Sum.elim_inl]
  · intro j ne x hx h
    by_contra free
    obtain ⟨τ, e, quiet⟩ := idle j ne free
    rw [e] at hx
    simp [relays j τ x hx h] at quiet
  · intro s j ne
    simp only [update_of_ne ne, same j ne, and_self]
  · intro x β hβ s hs
    exact ⟨(s.1.1, some (s.1.2, ⊥, 0)), by rw [update_self]; rfl, by rw [sent_of_complete hβ hs]; rfl⟩

theorem assemble_succ (D : ℕ → ℕ) (d : Fin V → S.Scripts p ⊕ S.Sent (r + 1) p) : S.assemble D (r + 1) d =
    (S.assemble D r fun j => (d j).map id (S.earlier r)).bind fun s => S.roundOf (r + 1) (D (r + 1)) (fun j σ => S.draft r σ (s j)) d := by
  simp only [assemble, roundOf]

/-- **A run can be drawn alone, and the others around it.** -/
theorem assemble_isolate (hV : V ≤ p * p) {D : ℕ → ℕ} (r : ℕ) (d : Fin V → S.Scripts p ⊕ S.Sent r p) (mine : d i = .inl σ)
    (room : ∀ t ≤ r, S.Room (D t) t d i) :
    S.assemble D r d = (S.alone σ r).bind fun s => (S.assemble D r (update d i (.inr s.1))).map (update · i s) := by
  induction r with
  | zero =>
    simpa only [assemble, alone, roundOf] using roundOf_isolate (r := 0) (own := fun _ _ => .pure ((), none)) hV mine (room 0 le_rfl)
      (fun _ _ => rfl) fun _ _ x hx h => by obtain rfl := Finset.mem_singleton.1 (Law.support_pure _ ▸ hx); cases h
  | succ r ih =>
    have before := ih (fun j => (d j).map id (S.earlier r)) (by rw [mine]; rfl) fun t ht => by
      obtain ⟨busy, few, idle⟩ := room t (by omega)
      exact ⟨busy, few, fun j ne free => (idle j ne free).imp fun _ h => ⟨by simp only [h.1]; rfl, h.2⟩⟩
    have last (s : S.Stage r p) (c : Fin V → S.Stage r p) := roundOf_isolate (own := fun j σ => S.draft r σ (update c i s j))
      (own' := fun j σ => S.draft r σ (c j)) hV mine (room _ le_rfl) (fun j ne => by simp only [update_of_ne ne])
      fun _ _ _ hx h => ⟨r.succ_ne_zero, (of_draft hx).2 h⟩
    rw [assemble_succ, before, alone]
    simp -implicitDefEqProofs only [assemble_succ, advance, Law.bind_bind, Law.map_bind, Law.bind_map, last, update_self]
    refine Law.bind_congr _ fun s => ?_
    rw [Law.bind_comm]
    refine Law.bind_congr_support _ fun s' hs' => ?_
    simp only [singly, Law.mem_support_bind] at hs'
    obtain ⟨x, hx, β, hβ, hs'⟩ := hs'
    obtain ⟨m, past⟩ := (of_draft hx).1
    suffices update (fun j => (d j).map id (S.earlier r)) i (.inr s.1) = fun j => (update d i (.inr s'.1) j).map id (S.earlier r) by rw [this]
    ext1 j
    by_cases h : j = i
    · rw [h, update_self, update_self, sent_of_complete hβ hs', past]; rfl
    · rw [update_of_ne h, update_of_ne h]

/-! ## This is the half-batch of the protocol -/

variable (S r)

/-- The state of the protocol: the messages, and the opening if Alice planted it. -/
def stateOf (alice : AliceScript p S.marked) (s : S.Stage r p) : S.State r p :=
  ⟨s.1.1, (s.1.2, commit s.2.1 s.2.2), if r ≠ 0 ∧ alice.relays r then 0 else s.2.2⟩

def offerOf (x : S.Draft r p) : S.Past p r × Option (S.Offer r p) := (x.1, x.2.map fun y => (y.1, commit y.2.1 y.2.2))

theorem send_eq (D : ℕ) (alice : Fin V → AliceScript p S.marked) (prepare : Fin V → Law (S.Draft r p))
    (relays : ∀ i, ∀ x ∈ (prepare i).support, x.2.isSome ↔ r ≠ 0 ∧ (alice i).relays r) :
    (Law.pi fun i => (prepare i).map (S.offerOf r)).bind (S.send r D alice) =
      (together (S.prescribes r) D prepare fun i => S.complete r (alice i)).map fun s i => S.stateOf r (alice i) (s i) := by
  rw [Law.pi_map, Law.map_bind, together, Law.bind_map]
  refine Law.bind_congr_support _ fun x hx => ?_
  rw [send, Law.bind_map]
  refine congrArg₂ Law.bind (by simp [offerOf, prescribes, comp_def]) (funext fun body => ?_)
  refine (congrArg Law.pi (funext fun i => ?_)).trans (Law.pi_map _ fun i => S.stateOf r (alice i))
  have := relays i _ (Law.mem_support_pi.1 hx i)
  generalize x i = y at this ⊢
  obtain ⟨past, _ | y⟩ := y
  · simp only [offerOf, Option.map_none, complete, Law.bind_map, Law.map_map, stateOf, ite_eq_right (mt this.2 nofun)]; rfl
  · simp only [offerOf, Option.map_some, complete, Law.map_pure, stateOf, ite_eq_left (this.1 rfl)]

/-- Alice never relays twice running, so she always knows the opening that she needs. -/
theorem rounds_eq (D : ℕ → ℕ) (σ : Fin V → S.Scripts p) :
    ∀ r, (∀ i, ∀ t < r, (σ i).1.relays (t + 1) → (σ i).1.relays t = false) →
      S.rounds D (fun i => (σ i).1) (fun i => (σ i).2) r =
        (S.assemble D r fun i => .inl (σ i)).map fun s i => S.stateOf r (σ i).1 (s i)
  | 0, _ => by
    refine Eq.trans ?_ (S.send_eq 0 (D 0) (fun i => (σ i).1) (fun _ => .pure ((), none)) (by simp))
    simp only [Law.map_pure, Law.pi_pure]; rfl
  | r + 1, alternates => by
    rw [rounds, rounds_eq D σ r fun i t ht => alternates i t (by omega), Law.map_bind, assemble, Law.bind_map]
    refine Law.bind_congr _ fun s => Eq.trans (congrArg (Law.bind · _) (congrArg Law.pi (funext fun i => ?_)))
      (S.send_eq (r + 1) (D (r + 1)) (fun i => (σ i).1) (fun i => S.draft r (σ i) (s i)) fun i x hx => ?_)
    · rw [exchange, draft, Law.bind_map]
      refine (congrArg (Law.bind · _) (S.reply_commit r (σ i).2 (s i).2)).trans ?_
      rw [Law.map_bind]
      refine Law.bind_congr_support _ fun a ha => ?_
      split_ifs with relays
      · simp only [stateOf, alternates i r (by omega) relays, Bool.false_eq_true, and_false, ite_false, S.relay_answer r ha]; rfl
      · rfl
    · obtain ⟨a, -, hx⟩ := Law.mem_support_bind.1 hx
      split_ifs at hx with relays
      · obtain ⟨_, -, hx⟩ := Law.mem_support_bind.1 hx
        obtain ⟨_, -, rfl⟩ := Law.mem_support_map.1 hx
        simp [relays]
      · rw [Law.support_pure, Finset.mem_singleton] at hx
        simp [hx, relays]

end EKEX.Schedule
