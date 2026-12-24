import PrunedLedger.TokenStepForgeries
import PrunedLedger.TokenAuthorityGame
import PrunedLedger.HostRuns
/-! The authority game: enrolment, MACs, requests to devices, stripping, corruption and a derived chain. -/
namespace PrunedLedger.M
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
variable (T : Table) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (Q : Kem) (dc : Nat)
namespace ForgeryGame
variable {U n : Nat} {X Y : Type} [DecidableEq X] [DecidableEq Y] (enc : X ⊕ Y → List Nat)
  (un : Y → Option (Nat × X × Nat))
/-- an enrolment; un reads the point of a MAC as (avk, type and label, place); part is the point of the part -/
structure Card (U : Nat) (X Y : Type) where (a : Fin U) (x : X) (A : Shared) (π : Nat) (part mac : Y)
/-- the test of enrolment on the device's vk, `tk`, vr (p) and its word w at c.part -/
abbrev Card.Ok (c : Card U X Y) (p : List Nat) (w : Nat) : Prop := let A := c.A; let k := (p.getD 0 0, p.getD 1 0)
  un c.mac = some (A.avk H, c.x, c.π) ∧
  (enc (.inl c.x) = [0, A.lab] ∧ A.lab < 8 ∧ A.thr = 1 ∧ A.pairs = [k] ∧ A.vr = p.getD 2 0 ∧ c.π = 0 ∨
    enc (.inl c.x) = [1, A.lab] ∧ enc (.inr c.part) = 2 :: A.lab :: A.lz :: A.thr :: A.leaves H ∧
    A.vr = H .vr (A.lab :: A.lz :: A.parts) ∧ 2 ≤ A.thr ∧ A.thr ≤ A.pairs.length ∧ A.pairs.length ≤ 16 ∧
    (∀ r ∈ T.rows, A.thr ≤ r.tmax) ∧ (A.pairs.map (·.1)).Nodup ∧ (A.pairs.map (·.2)).Nodup ∧
    A.pairs[c.π]? = some k ∧ A.parts[c.π]? = some w)
/-- a request to device a for its key x at place π -/
structure Lg (U : Nat) (X Y : Type) extends Rq where (a : Fin U) (x : X) (π : Nat) (mac : Y) (ps : List Pay)
abbrev Lg.Ok (r : Lg U X Y) (p : List Nat) : Prop := un r.mac = some ((r.R.pol H).avk H, r.x, r.π) ∧ r.R.Seen T H ∧
  (D5 H Q (r.R.acct H) (T.rowOf r.R.eff) r.R.toRun r.ps ∧ r.R.m = 0) ∧ r.R.key = (p.getD 0 0, p.getD 1 0)
abbrev Lg.Signs (r : Lg U X Y) : Prop := r.R.avk = (r.R.pol H).avk H
inductive AdvW (U : Nat) (X Y : Type) | out (d : DChain) (o : OwnNamed) (f : Nat)
  | pub (a : Fin U) (x : X) (k : List Nat → AdvW U X Y) | strip (a : Fin U) (x : X) (b : Bool) (k : List Nat → AdvW U X Y)
  | part (a : Fin U) (y : Y) (k : Nat → AdvW U X Y) | corrupt (a : Fin U) (k : Nat → AdvW U X Y)
  | enrol (c : Card U X Y) (k : List Nat → AdvW U X Y) | press (r : Lg U X Y) (k : List Nat → AdvW U X Y)
/-- keys used, keys stripped, devices corrupted, enrolments, accepted requests -/
structure St (U : Nat) (X Y : Type) where
  (used : List (Fin U × X)) (cut : List (Fin U × X × Bool)) (cor : List (Fin U)) (cards : List (Card U X Y))
  (log : List (Lg U X Y))
variable (sd : Fin U → Fin n)
def pubs (a : Fin U) (x : X) : List Nat := Op.pub.run H S G ((real H enc (sd a)).key x)
/-- the final state and output -/
def playW : AdvW U X Y → St U X Y → St U X Y × DChain × OwnNamed × Nat
  | .out d o f, s => (s, d, o, f)
  | .pub a x k, s => playW (k (pubs H S G enc sd a x)) { s with used := (a, x) :: s.used }
  | .strip a x b k, s => playW (k [((real H enc (sd a)).key x).sec b]) { s with cut := (a, x, b) :: s.cut }
  | .part a y k, s => playW (k (if un y = none then (real H enc (sd a)).aux y else 0)) s
  | .corrupt a k, s => playW (k (sd a)) { s with cor := a :: s.cor }
  | .enrol c k, s => let d := real H enc (sd c.a); let s := { s with used := (c.a, c.x) :: s.used }
      if un c.part = none ∧ c.Ok T H enc un (pubs H S G enc sd c.a c.x) (d.aux c.part) then
        playW (k [d.aux c.mac]) { s with cards := c :: s.cards } else playW (k []) s
  | .press r k, s => let d := real H enc (sd r.a); let s := { s with used := (r.a, r.x) :: s.used }
      if r.tag = d.aux r.mac ∧ r.Ok T H Q un (pubs H S G enc sd r.a r.x) then
        playW (k (1 :: if r.Signs H then (LinkedTokens.op T H r.toRq).run H S G (d.key r.x) else [])) { s with log := r :: s.log }
      else playW (k []) s
variable (s : St U X Y) (d : DChain)
def St.world : World := let pr := fun a x => ((real H enc (sd a)).key x).pair H S
  ⟨(s.used.filter (·.1 ∉ s.cor)).map fun e => pr e.1 e.2, (s.cut.filter (!·.2.2)).map fun e => pr e.1 e.2.1,
    (s.cut.filter (·.2.2)).map fun e => pr e.1 e.2.1⟩
def St.runs : List Press := (s.log.filter (·.Signs H)).map (·.R)
def St.calls : List Call := s.log.flatMap (fun r => (.eta, [r.η, r.R.eff.a 0]) :: r.R.calls T H) ++ s.cards.flatMap (·.A.calls H)
/-- nothing is forged: MACs of uncorrupted devices come from enrolments, and stamps hold no forged backing -/
def St.Sound : Prop := (∀ r ∈ s.log, r.a ∉ s.cor → ∃ c ∈ s.cards, c.a = r.a ∧ c.mac = r.mac) ∧
  (Clean H (d.calls T H dc ++ s.calls T H) → ∀ t ∈ d.st, ∀ A, Unforged T H S G (d.calls T H dc) (T.row t.h).file t.ds
    (s.runs H) ((s.world H S enc sd).Lost (T.row t.h).file) A)
/-- a nullifier of a safe account is shown with no run that lists it, or an uncorrupted device
ran for one avk from two places, or on thr, vr that it did not enrol -/
abbrev St.Steals (o : OwnNamed) (f : Nat) : Prop :=
  ((d.Ok T H S G dc ∧ o.1.Of H (o.2.1.avk H) o.2.2 ∧ ∃ x ∈ forms d.ch, o.1.nf H f ∈ x.2.shows ∧
      o.2.1.Safe ((s.world H S enc sd).Lost (T.row x.1).file) ∧ ¬ ∃ R ∈ s.runs H, R.avk = o.2.1.avk H ∧ R.eff = x.2.eff ∧
        ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf d.ch (o.1.cm H) → v = o.1.v)) ∨
    ∃ r ∈ s.log, r.a ∉ s.cor ∧ ((∃ r' ∈ s.log, r'.a = r.a ∧ (r'.R.pol H).avk H = (r.R.pol H).avk H ∧ r'.π ≠ r.π) ∨
      ¬ ∃ c ∈ s.cards, c.a = r.a ∧ c.A.pairs[r.π]? = some r.R.key ∧ c.A.pol H = r.R.pol H ∧ c.A.vr = r.R.vr))
/-- the same on a clean list -/
def St.Theft (o : OwnNamed) (f : Nat) : Prop := Clean H (d.all T H dc ++ s.calls T H ++ o.calls H [f]) ∧
  s.Steals T H S G dc enc sd d o f
/-! The reduction to the forgery game: it keeps the log u and the public keys e, and names a forgery found in the steps -/
def cands : List (Bool × Nat × Nat × Nat) := d.st.flatMap fun t => (slotsOf t.ds).flatMap fun z =>
  (d.calls T H dc).map (fun c => (false, 0, c.val H, z.sig)) ++ (t.ds.flatMap (·.takes)).flatMap fun
    | .dr u _ k => [z.sig, k].map fun x => (true, z.η, u, x) | _ => []
def AdvW.raw : AdvW U X Y → List (Fin U × X × Op) → List (Fin U × X × List Nat) → List (Fin U) → Adv U X Y
  | .out d _ _, u, e, c => match (e.product (cands T H dc d)).find? fun (p, b, η, m, t) => p.1 ∉ c ∧
        (p.1, p.2.1, .strip b) ∉ u ∧ (∀ v ∈ u, v.1 = p.1 → v.2.1 = p.2.1 → m ∉ v.2.2.log b) ∧
        vf H S G b (p.2.2.getD b.toNat 0) η m t with
      | some (p, b, η, m, t) => .out p.1 p.2.1 b η m t | none => .stop
  | .pub a x k, u, e, c => .use a x .pub fun p => (k p).raw ((a, x, .pub) :: u) ((a, x, p) :: e) c
  | .strip a x b k, u, e, c => .use a x (.strip b) fun v => (k v).raw ((a, x, .strip b) :: u) e c
  | .part a y k, u, e, c => if un y = none then .aux a y fun v => (k v).raw u e c else (k 0).raw u e c
  | .corrupt a k, u, e, c => .corrupt a fun v => (k v).raw u e (a :: c)
  | .enrol q k, u, e, c => .use q.a q.x .pub fun p => let u := (q.a, q.x, .pub) :: u; let e := (q.a, q.x, p) :: e
      if un q.part = none then .aux q.a q.part fun w =>
        if q.Ok T H enc un p w then .aux q.a q.mac fun v => (k [v]).raw u e c else (k []).raw u e c
      else (k []).raw u e c
  | .press r k, u, e, c => .try r.a r.mac r.tag fun ok => .use r.a r.x .pub fun p =>
      let u := (r.a, r.x, .pub) :: u; let e := (r.a, r.x, p) :: e
      if ok ∧ r.Ok T H Q un p then if r.Signs H then .use r.a r.x (LinkedTokens.op T H r.toRq) fun v =>
        (k (1 :: v)).raw ((r.a, r.x, LinkedTokens.op T H r.toRq) :: u) e c else (k [1]).raw u e c
      else (k []).raw u e c
end ForgeryGame
end PrunedLedger.M
