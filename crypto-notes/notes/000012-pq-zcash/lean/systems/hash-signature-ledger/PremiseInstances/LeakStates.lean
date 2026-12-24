import Ledger.LeakTableRepeats
import PremiseInstances.DesignSizes
/-! A state that meets the hypotheses of the leak table, at the constants of the page and with the toy hash: two accounts show an
address each, one deposits, releases, plans a payment from the deposit and hands out its job. -/
namespace PrunedLedger.LeakStates
open Hide CheckInstances
set_option maxRecDepth 100000
mutual
def eqb : T → T → Bool
  | .w a, .w b => a == b
  | .atom a, .atom b => a == b
  | .h t a, .h u b => t == u && eqbs a b
  | _, _ => false
def eqbs : List T → List T → Bool
  | [], [] => true
  | x :: a, y :: b => eqb x y && eqbs a b
  | _, _ => false
end
mutual
theorem eqb_iff : ∀ x y : T, eqb x y = true ↔ x = y
  | .h t a, .h u b => by simp [eqb, eqbs_iff a b]
  | .w _, .w _ | .atom _, .atom _ | .w _, .atom _ | .w _, .h .. | .atom _, .w _ | .atom _, .h .. | .h .., .w _
  | .h .., .atom _ => by simp [eqb]
theorem eqbs_iff : ∀ a b : List T, eqbs a b = true ↔ a = b
  | x :: a, y :: b => by simp [eqbs, eqb_iff x y, eqbs_iff a b]
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [eqbs]
end
instance : DecidableEq T := fun x y => decidable_of_iff _ (eqb_iff x y)
instance : DecidablePred (Tm.IsW : T → Prop) := fun x => by cases x <;> unfold Tm.IsW <;> infer_instance
instance (n : T → T) : DecidablePred (Opened n) := fun x => by cases x <;> unfold Opened <;> infer_instance
mutual
def size : T → Nat | .h _ a => sizes a + 1 | _ => 1
def sizes : List T → Nat | [] => 0 | x :: a => size x + sizes a
end

def ω : K Tag Nat → Nat | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a
def word : T → Nat | .w v => v | _ => 0
/-- a node whose arguments have been read: its drawn word, or the hash of its arguments if all are words, or itself -/
def look (D : List (T × Nat)) (y : T) : T := match D.find? (eqb ·.1 y), y with
  | some e, _ => .w e.2
  | none, .h t b => if ∀ x ∈ b, x.IsW then .w (ω (.call t (b.map word))) else .h t b
  | none, y => y
mutual
def read (D : List (T × Nat)) : T → T
  | .w v => .w v | .atom i => look D (.atom i) | .h t a => look D (.h t (reads D a))
def reads (D : List (T × Nat)) : List T → List T
  | [] => [] | x :: a => read D x :: reads D a
end
theorem reads_eq (D) : ∀ a, reads D a = a.map (read D)
  | [] => rfl | x :: a => by simp [reads, reads_eq D a]
def top (n : T → T) : T → T | .h t a => .h t (a.map n) | x => x
/-- If the keys of D are the drawn nodes with their arguments read, and each reads as its word, then read D is the normal form. -/
theorem fix_of {L D : List (T × Nat)} (h1 : ∀ d ∈ D, ∃ e ∈ L, top (read D) e.1 = d.1) (h2 : ∀ e ∈ L, read D e.1 = .w e.2)
    (h3 : (0 :: L.map (·.2)).Nodup) : Fix ω L [] (read D) := by
  have miss : ∀ x, ¬ x.IsW → (∀ e ∈ L, ¬ Same (read D) x e.1) → D.find? (eqb ·.1 (top (read D) x)) = none := fun x w h =>
    List.find?_eq_none.2 fun d m q => by
      obtain ⟨⟨y, v⟩, me, g⟩ := h1 d m
      refine h _ me ?_
      have := g.trans ((eqb_iff _ _).1 q)
      cases x <;> cases y <;> simp_all [top, Same, Tm.IsW]
  refine ⟨fun _ => rfl, fun e m x s => ?_, fun i h => ?_, fun t a vs h q => ?_, fun t a h o => ?_, h3, nofun⟩
  · rw [← h2 e m]; generalize e.1 = y at s
    cases x <;> cases y <;> simp_all [Same, read, reads_eq]
  · have := miss _ id h; simp only [top] at this; simp [read, look, this]
  · have := miss _ id h; simp only [top, q] at this
    simp [read, reads_eq, look, this, q, Tm.IsW, Function.comp_def, word]
  · have := miss _ id h; simp only [top] at this
    simp only [read, reads_eq, look, this]; exact if_neg fun g => o (opened_iff.2 g)
/-- keys of the drawn nodes, smaller nodes first -/
def keysOf (L : List (T × Nat)) : List (T × Nat) := L.foldl (fun D e => (top (read D) e.1, e.2) :: D) []
/-- a node that is not known gets the next word -/
def draw (L : List (T × Nat)) (x : T) : List (T × Nat) :=
  if (read (keysOf L) x).IsW then L else L.orderedInsert (fun a b => size a.1 ≤ size b.1) (x, L.length + 1)

abbrev E : Env 2 T := envT ToySizeRuns.S [1, 2]
def deposit : Entry 2 T := ⟨0, ⟨[], [(pkOf E 0 0, 30), (pkOf E 0 1, 10)], pkOf E 0 2, 0, 0, -40, 77, [], 9, []⟩, .atom 1, decT 5 [6, 7]⟩
def payment : Entry 2 T := ⟨0, ⟨[(0, deposit.note E 0 (pkOf E 0 0, 30))], [(pkOf E 1 0, 20)], pkOf E 0 3, 10, 1, 0, 0, [], 9, []⟩,
  .atom 3, decT 14 [15, 16]⟩
def log : List (Ev 2) := [.init, .address 0 0, .address 1 0, .plan deposit, .release deposit [] 0 0, .plan payment, .job payment 0]
def drawn : List (T × Nat) := (log.flatMap (·.terms PD E)).foldl draw []
def reading : T → T := read (keysOf drawn)
/-- What is computed on this state. -/
theorem computed : ((∀ d ∈ keysOf drawn, ∃ e ∈ drawn, top reading e.1 = d.1) ∧ (∀ e ∈ drawn, reading e.1 = .w e.2) ∧ (0 :: drawn.map (·.2)).Nodup) ∧
    ((∀ x ∈ drawn, ∃ ev ∈ log, x.1 ∈ ev.terms PD E) ∧ (∀ ev ∈ log, ∀ x ∈ ev.terms PD E, (reading x).IsW) ∧
      reading (deposit.co E 0 0) ≠ reading (payment.co E 0 0)) ∧
    ((reading ((deposit.op PD E 0).desc .h)).IsW ∧ ¬ Opened reading ((deposit.op PD E 0).desc .h)) ∧
      Opened reading ((payment.op PD E 0).desc .h) ∧ ∀ a, ¬ (reading (E.sk a)).IsW := by decide +kernel
theorem drawn_fix : Fix ω drawn [] reading := fix_of computed.1.1 computed.1.2.1 computed.1.2.2
/-- The state is a Log state, hence a Pre state, with two plans. -/
theorem log_met : Log PD E ω drawn [] reading [deposit, payment] log where
  fix := drawn_fix
  drawn := computed.2.1.1
  shown ev m := ⟨by
    simp only [log, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [trivial, trivial, trivial, .head _, .head _, .tail _ (.head _), ⟨.tail _ (.head _), by decide⟩],
    computed.2.1.2.1 ev m⟩
  z := by rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩]
  ins := by
    rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    · exact ⟨by decide, nofun⟩
    · refine ⟨by decide, ?_⟩
      rintro _ (_ | ⟨_, ⟨⟩⟩)
      exact ⟨⟨.inr ⟨0, 0, rfl⟩, .inr ⟨deposit, .head _, .inl ⟨0, _, rfl, rfl⟩⟩⟩, rfl⟩
  one := by
    have d := computed.2.1.2.2
    rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) s
    exacts [rfl, absurd (drawn_fix.congr s) d, absurd (drawn_fix.congr s).symm d, rfl]
theorem pre_met : Pre PD E ω drawn [] reading [deposit, payment] log := log_met.toPre
/-- The released descriptor of the deposit is a handle, that of the payment is open, and the seeds are secret. -/
theorem handles : let x := (deposit.op PD E 0).desc .h
    (¬ x.IsW ∧ Kn reading x ∧ ¬ Opened reading x) ∧ Opened reading ((payment.op PD E 0).desc .h) ∧ ∀ a, ¬ Kn reading (E.sk a) :=
  ⟨⟨id, computed.2.2.1⟩, computed.2.2.2⟩
end PrunedLedger.LeakStates
#print axioms PrunedLedger.LeakStates.log_met
#print axioms PrunedLedger.LeakStates.handles
