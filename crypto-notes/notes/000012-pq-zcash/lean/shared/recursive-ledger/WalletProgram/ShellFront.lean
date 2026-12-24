import WalletProgram.WalletProgram
/-! What the shell calls. t: the tip on the screen that the user read. A word that arms or shows and waited longer than a sleep, or a payment
    said off a screen under which a file was mined or an own item spent, is read as look and told; no other word is touched. -/
namespace LedgerRules.ConsentProgram
variable {E : Env} (c : Ctx E) (s : State E) (t : E.I)
def moved : Bool := s.core.any fun k => k.v.tip ≠ t && let h := ((k.v.ids.toList.idxOf? t).map (· + 1)).getD 0
  (h + 8 < k.v.ids.size || k.v.box.any (h < ·.dead)) || s.pend.any fun q => k.v.mined.any fun m => m.1 = E.txid q.plan && h < m.2
/-- the screen's word 'replaced' (or paid): an input of a file of act a is spent -/
def gone (a : E.I) : Bool := s.core.any fun k => s.pend.all (fun q => q.aid ≠ a || !k.v.due q) && s.pend.any fun q => q.aid = a && k.v.box.any fun e => e.dead ≠ 0 && (E.ins q.plan).contains (E.nid e.x)
/-- at the tip of the ask: all inputs held, one input set for the act: a retry can only respend them -/
def pinned (q : E.Q) : Bool := s.core.any fun k => s.sureOf[1]? = some k.v.tip && (E.ins q.plan).all k.v.has && s.pend.all fun y => y.aid ≠ q.aid || (E.ins y.plan).isPerm (E.ins q.plan)
/-- a file put to the user was displaced by a spend under 10 deep -/
def thin10 : Bool := s.core.any fun k => s.pend.any fun q => s.sureOf.contains q.rid && k.v.box.any fun e => e.dead ≠ 0 && k.v.ids.size < e.dead + 9 && (E.ins q.plan).contains (E.nid e.x)
/-- files of unpaid acts with an input spent at a height that passes p -/
def hit (p : Nat → Bool) : List E.Q := s.core.toList.flatMap fun k => s.pend.filter fun q => s.pend.all (fun y => y.aid ≠ q.aid || !k.v.mined.any (·.1 = E.txid y.plan)) &&
  k.v.box.any fun e => e.dead ≠ 0 && p e.dead && (E.ins q.plan).contains (E.nid e.x)
/-- a spend under 10 deep displaced an open payment -/
def alien : Bool := s.core.any fun k => !(hit s fun d => k.v.ids.size < d + 9).isEmpty
/-- an ordinary earlier payment: in work, to other payees, mined at d with all its inputs spent there -/
def plain (k : HostCore.St E.sys) (x : E.Act) (d : Nat) (q : E.Q) : Bool := k.v.mined.contains (E.txid q.plan, d) && !q.stop && !q.nay && !E.kin q.plan x && (k.armed.lookup (E.sys.rid q)).isSome && signed k q && able k q &&
  E.lives q.plan k.v.ids.size && (E.till q.plan = 0 || k.v.ids.size ≤ E.till q.plan) && (E.ins q.plan).all fun i => k.v.box.any fun e => e.dead = d && E.nid e.x = i
/-- a file reads as mined under 10 deep and is no ordinary payment -/
def young (x : E.Act) : Bool := s.core.any fun k => s.pend.any fun q => k.v.mined.any fun m => k.v.ids.size < m.2 + 9 && m.1 = E.txid q.plan && !plain k x m.2 q
def stale : In E → Bool
  | .user (.pay x) => (c.arr + E.gap < c.now || (gone s (E.aid x) || alien s || young s x)) || moved s t
  | .user (.go .plan _) | .user (.go .press _) | .user (.go .redo _) => c.arr + E.gap < c.now || moved s t
  | .user (.go .doubt a) => (c.arr + E.gap < c.now || thin10 s) || s.pend.any fun q => q.aid = a && !pinned s q      -- a retry is waived only if it must take the same inputs
  | .user (.go ..) | .user (.issue _) => c.arr + E.gap < c.now | _ => false
/-- a rescan before the keys would be lost -/
def early : In E → Bool | .user .rescan => s.core.isNone | _ => false
def front (i : In E) : R E := if stale c s t i && (c.arr + E.gap < c.now || (s.on c).isSome) || early s i then let r := step c s (.user .look); (r.1, .note "look-again" :: r.2) else step c s i
/-- a waiver that is taken first drops the waived files that are not due: a fork does not send them again -/
def waived : In E → List E.Q
  | .user (.go .doubt a) => if stale c s t (.user (.go .doubt a)) ∨ s.sureOf.head? ≠ some a then [] else (s.on c).toList.flatMap fun k => s.pend.filter fun q => s.sureOf.contains q.rid && !k.v.due q
  | _ => []
/-- What the shell calls. A displaced file is dropped at once: if the spend is undone it is owed, not sent. -/
def gate (i : In E) : R E := (each (waived c s t i ++ (hit s fun _ => true).filter (!·.stop)) s fun q s => step c s (.user (.drop q.rid))).then (front c · t i)
/-- a word handled as it arrives, off the current screen, is a step of the games if it is no rescan, a pay has gone, alien and young false, and a doubt has thin10 false and no pending file of its act -/
theorem front_eq (h : c.now ≤ c.arr) (e : ∀ k ∈ s.core, k.v.tip = t) (i) (n : ∀ a, i = .user (.go .doubt a) → thin10 s = false ∧ ∀ q ∈ s.pend, q.aid ≠ a) (g : ∀ x, i = .user (.pay x) → (gone s (E.aid x) = false ∧ alien s = false) ∧ young s x = false) (r : i ≠ .user .rescan) : front c s t i = step c s i := by
  have m : moved s t = false := by unfold moved; cases x : s.core; rfl; simp [e _ x]
  have : stale c s t i = false := by unfold stale; split <;> simp [m] <;> first | omega | exact ⟨⟨by omega, (n _ rfl).1⟩, fun q m e => absurd e ((n _ rfl).2 q m)⟩ | exact ⟨by omega, g _ rfl⟩
  have z : early s i = false := by unfold early; split; exact absurd rfl r; rfl
  simp [front, this, z]
theorem front_step (i) : ∃ j, (front c s t i).1 = (step c s j).1 ∧ (j = i ∨ j = .user .look) ∧ ∀ o ∈ (front c s t i).2, o ∈ (step c s j).2 ∨ o = .note "look-again" := by
  unfold front; split; exact ⟨_, rfl, .inr rfl, fun _ m => (List.mem_cons.1 m).symm⟩; exact ⟨_, rfl, .inl rfl, fun _ => .inl⟩
theorem front_drop (i) : front c s t (.user (.drop i)) = step c s (.user (.drop i)) := rfl
/-- a payment is read as such only if every mined file lies at or under the tip that was read -/
theorem front_seen {x k q m} (p : stale c s t (.user (.pay x)) = false) (a : s.core = some k) (b : q ∈ s.pend) (d : m ∈ k.v.mined) (e : m.1 = E.txid q.plan) :
    k.v.tip = t ∨ m.2 ≤ ((k.v.ids.toList.idxOf? t).map (· + 1)).getD 0 := by
  simp only [stale, moved, a, Option.any_some, Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.any_eq_false, List.any_eq_true, decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at p
  exact p.2.imp Decidable.not_not.1 fun y => Nat.le_of_not_lt fun z => y.2 q b ⟨m, d, e, z⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.front_eq
#print axioms LedgerRules.ConsentProgram.front_seen
