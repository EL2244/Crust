import WalletProgram.GameLaws
/-! What liveness needs of honest devices in the key phase and for addresses. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E) (U : Univ L.prog) (G : HushGames.Env N)
/-- p's device answers q with pages s and reply y, whatever the coin -/
def Ans (p : Nat) (q : Gp N × Req E) (s : Scr N.I) (y : Rep E × Sigs N.I) : Prop := ∀ sd ∈ G.seeds[p]?, ∀ co, ∃ pg, L.dev sd q co = some (pg, y) ∧ N.read pg = some s
def Gave (p : Nat) (d : E.Cd) : Prop := ∃ q s y, Drew U G p q s (.card d, y)
/-- a full set of cards of singles -/
def Set1 (p b : Nat) (l : List E.Cd) : Prop := (∀ d ∈ l, Gave L U G p d ∧ (L.fn0 none b).cdAcct d < E.accts) ∧ (l.map (L.fn0 none b).cdAcct).Nodup ∧ l.length = E.accts
/-- the host finds account i for the address; the device shows it under this name -/
def Shw (g : Gp N) (k : E.K) (a : N.I) (lab : Bool × N.I) (i p : Nat) (d : E.Cd) : Prop := ∀ j, ∃ x, L.choice k a j = some x ∧ ∀ l tip co, ∃ z, E.addr k l tip x co = some (i, z) ∧
  (U.rq p (g, .shw d z) → ∃ f s y, Ans L G p (g, .shw d z) (.addr a f s lab) y) ∧ ∀ t ∈ L.tags (g, .shw d z), t.2 ∈ L.gave (.card d)
structure LawQk : Prop where
  accts : 0 < E.accts ∧ E.accts = N.accts
  tag : ∀ {sd q co pg r y}, L.dev sd q co = some (pg, r, y) → (∃ d, r = .card d) ∨ (∃ b x, r = .part b x) → L.tags q = []
  one : ∀ {p i}, i < E.accts → U.rq p (none, .one i) → ∃ a d y, Ans L G p (none, .one i) (.one i a) (.card d, y) ∧ ∀ b, (L.fn0 none b).cdAcct d = i
  keys1 : ∀ {p sd}, G.seeds[p]? = some sd → ∀ {b l}, Set1 L U G p b l → ∃ k, (L.fn0 none b).keys1 l = some k ∧
    (∀ l', Set1 L U G p b l' → (L.fn0 none b).keys1 l' = some k) ∧ ∀ d ∈ l, let i := (L.fn0 none b).cdAcct d; Shw L U G none k (N.avk (N.one sd i)) (true, N.nm i) i p d
  rt : ∀ g r, L.ro g (L.unro (L.ro g r)) = L.ro g r
def ShwAt (j : Nat) (g : Gp N) (k : E.K) (a : N.I) (lab : Bool × N.I) (i p : Nat) (d : E.Cd) : Prop := ∃ x, L.choice k a j = some x ∧ ∀ l tip co, ∃ z, E.addr k l tip x co = some (i, z) ∧
  (U.rq p (g, .shw d z) → ∃ f s y, Ans L G p (g, .shw d z) (.addr a f s lab) y) ∧ ∀ t ∈ L.tags (g, .shw d z), t.2 ∈ L.gave (.card d)
def _root_.LedgerRules.HushGames.Grp.gp (γ : Grp N) : Gp N := some (γ.label, γ.t, γ.mem.length)
/-- the roster fitted a card -/
def Ft (γ : Grp N) (R : N.Ro) : Prop := ∃ b r d, (L.fn0 γ.gp b).fit r d = true ∧ R = L.ro γ.gp r
/-- a group; J: the kinds of address that it has -/
structure LawGr (J : Nat → Prop) (γ : Grp N) : Prop where
  enrol : ∀ {p q a y R r}, Drew U G p q (.enrol γ.label a γ.t γ.mem.length) y → L.prog.ros q = some R → N.many R = N.many (L.ro γ.gp r) → Ft L γ (L.ro γ.gp r) → U.rq p (γ.gp, .enrol r) →
    ∃ d y, Ans L G p (γ.gp, .enrol r) (.enrol γ.label a γ.t γ.mem.length) (.card d, y) ∧ ∀ b, (L.fn0 γ.gp b).fit r d = true
  keyR : ∀ {b r r' p p' d d'}, Gave L U G p d → Gave L U G p' d' → (L.fn0 γ.gp b).fit r d = true → (L.fn0 γ.gp b).fit r' d' = true → N.many (L.ro γ.gp r) = N.many (L.ro γ.gp r') → (L.fn0 γ.gp b).keysR r = (L.fn0 γ.gp b).keysR r'
  shw : ∀ {b r d p j}, J j → (L.fn0 γ.gp b).fit r d = true → Gave L U G p d → let a := N.avk (N.many (L.ro γ.gp r)); ShwAt L U G j γ.gp ((L.fn0 γ.gp b).keysR r) a (false, a) ((L.fn0 γ.gp b).cdAcct d) p d
end LedgerRules.ConsentProgram
