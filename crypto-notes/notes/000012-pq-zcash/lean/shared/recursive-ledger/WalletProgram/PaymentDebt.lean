import WalletProgram.MoveInduction
/-! The debt of a payment, single account: what the world needs of a program. Budgets are in passes of 7 s. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N}
/-- ask: the press is out; wait: a form starts at length n; due: bytes leave at u ms. r: passes needed after it -/
inductive Phs | ask (r : Nat) | wait (n r : Nat) | due (u r : Nat)
def Phs.res : Phs → Nat | .ask r | .wait _ r | .due _ r => r
/-- passes still needed, seen at time t on a chain of length l -/
def Phs.new (N : Net) (t l : Nat) : Phs → Nat | .ask r => r | .wait n r => N.pace * (n - l) + r | .due u r => (u - 1000 * t) / 7000 + 2 + r
def Phs.Next (N : Net) (t l : Nat) (a b : Phs) : Prop := b = a ∨ (∀ u r, b = .due u r → 1000 * t ≤ u) ∧ (∀ r, b ≠ .ask r) ∧ (b.new N t l < a.res ∨ ∃ u r, a = .due u r ∧ u + 7000 < 1000 * t)
def Sends (os : List (Out N P.Get P.Req P.Job)) (x : N.I) : List N.Form := os.filterMap fun | .send _ f => if N.txid (N.tx f) = x then some f else none | _ => none
def lim (P : Prog N) (top : Nat) : Nat := if top = 0 then P.bound.1 else 2 * P.bound.1 / 3
/-- inputs that leave the debt of act i standing -/
def Inp (U : Univ P) (w : World P) (i : Nat) (σ : N.I × N.I → Prop) : In N P.Msg P.Req P.Rep → Prop
  | .act j a _ hd => j ≠ i ∧ U.act j a ∧ (hd = [] ∨ 0 ∈ hd) | .drop j => j ≠ i ∧ ∃ a, U.act j a
  | .rep _ r none => ∃ z ∈ w.recs, z.lie = false ∧ z.q = r ∧ (z.use = true → z.id ≠ i) | .rep _ _ (some z) => ∀ g ∈ z.2, σ g | _ => True
def Fit (E : Env N) (w : World P) (h : Host P) (a : Pay N.I) (r : P.Req) (en : Nat) : Prop := (w.first (P.about r)).isNone ∧
  ∀ z y' j, devB E w h.own r N.gen = some (.pay z j, y') → en ≤ z.till ∨ en = w.best.length + N.life ∧ w.best.length + N.life + 8 ≤ a.till
/-- T: a debt: act, request, first length l0, end e. Ph d s t σ top φ: at clock t or later, last stepped at Seen, signatures in σ, no fee above top sent. Base: safety facts, assumed on Mid worlds. -/
structure Owe {U : Univ P} (E : Env N) (Y : Sync U) : Type 1 where
  (T : Type) (id l0 e : T → Nat) (q : T → P.Req) (pay : T → Pay N.I) (calm : Nat → Prop) (Base : World P → Host P → Prop)
  (Due : T → Chain N → Prop) (Yes : T → P.Rep × Sigs N.I → Prop) (Ph : T → P.St → Nat → (N.I × N.I → Prop) → Nat → Phs → Prop) (Seen : P.St → Nat → Prop) (Post : P.St → Chain N → Prop)
  tk : Nat → Prop := fun _ => True      -- the acts followed
  gap : 7 ≤ N.gap
  seen : ∀ {C t s} co x, Y.V C t s → (∀ u, Seen s u → Seen (P.step s t co x).1 u) ∧ (x = .tick → Seen (P.step s t co x).1 t)
  post : ∀ {w h c}, Base w h → c ∈ w.chains → Y.Lit h.st c → Post h.st c
  mono : ∀ {d s t u σ τ top φ}, t ≤ u → (∀ x, σ x → τ x) → Ph d s t σ top φ → Ph d s u τ top φ
  cap : ∀ {d s t σ top φ c}, Ph d s t σ top φ → Y.Lit s c → 0 < φ.res ∧ φ.new N t c.length ≤ N.pace * lim P top ∧ ∀ n r, φ = .wait n r → n ≤ c.length → ¬Y.On s t
  /-- a block that the game does not excuse keeps the plan due -/
  grow : ∀ {w h d b c t σ top φ}, Base w h → h.grp = none → Ph d h.st t σ top φ → Due d c → U.ch (b :: c) → c.length + 1 + N.life / 5 ≤ e d → N.row c.length = N.row (c.length + 1) → h.ln.know.contains (id d, P.about (q d)) →
    (∀ k ∈ h.accs E w, ∀ x ∈ spentIn k.1 0 c b, (∃ y ∈ h.ln.know, y.2 = x ∧ y.1 ≠ id d) ∧ ∀ u ∈ w.first x, ∀ i ∈ P.ins u.1.q, ∀ v ∈ w.first (P.about (q d)), i ∉ P.ins v.1.q) → Due d (b :: c)
  step : ∀ {w h d σ top φ k n m c c' u} co x, Base w h → h.grp = none → let s := h.st; let t := w.now; let b := w.best; let y := P.step s t co x
    Cx U w.chains b → Y.V w.chains t s → Y.G w.chains k s n → U.st s → U.st y.1 → U.word co → Heard U w.chains x →
    Ph d s t σ top φ → Y.Lit s c → Y.Lit y.1 c' → Post y.1 c' → Y.G w.chains k y.1 m → c <:+ c' → c' <:+ b → (∀ a, a <:+ b → l0 d ≤ a.length → Due d a) → b.length + N.life / 5 ≤ e d → (Y.cfg s).upto = 0 ∨ b.length + 1 < (Y.cfg s).upto →
    Seen s u → t ≤ u + N.gap → Inp U w (id d) σ x →
    (∃ f ψ, Sends y.2 (P.about (q d)) = [f] ∧ (∃ g, N.takes b f = some g ∧ ∀ z ∈ g, σ z) ∧ 0 < N.fee f ∧ (∀ r, ψ ≠ .ask r) ∧ (∀ v r, ψ = .due v r → 1000 * t ≤ v) ∧ Ph d y.1 t σ (max top (N.fee f)) ψ ∧
      (¬(c'.take P.bound.1).all N.full ∨ top < N.fee f ∨ N.top f ≤ N.fee f ∨ (pay d).cap < 2 * N.fee f)) ∨
    Sends y.2 (P.about (q d)) = [] ∧ ∃ ψ, Ph d y.1 t σ top ψ ∧ φ.Next N t c'.length ψ ∧ (∀ z, x = .rep 0 (q d) (some z) → Yes d z → ∀ r, ψ ≠ .ask r) ∧ (x = .tick → Y.On s t → ∀ v r, φ = .due v r → ψ = φ → 1000 * t < v)
  /-- one act a txid; payment pages are asked for acts -/
  one : ∀ {w h d c j}, Base w h → Due d c → w.asked (id d) (P.about (q d)) → w.asked j (P.about (q d)) → j = id d
  sole : ∀ {w h p a l l'}, Base w h → named E w p a l → named E w h.own a (true, l') → p = h.own
  mute : ∀ {w h i a ln lg v ag hd} co, Base w h → h.grp = none → let y := P.step h.st w.now co (.act i (.pay a ln lg v) ag hd); (∀ u, ¬Shows y.2 u) ∧ ∀ s f, .send s f ∉ y.2
  /-- an act whose press goes out opens the count; the device will draw pages that fit -/
  opn : ∀ {w h i a lg v ag hd k n r en} co, Base w h → h.grp = none → let s := h.st; let t := w.now; let b := w.best; let y := P.step s t co (.act i (.pay a false lg v) ag hd)
    Cx U w.chains b → Y.V w.chains t s → Y.G w.chains k s n → U.st s → U.st y.1 → U.word co → U.rq h.own r → w.acts[i]? = some (.pay a false lg v) → U.act i (.pay a false lg v) → hd = [] ∨ 0 ∈ hd →
    Y.Lit s b → Y.On s t → Post y.1 b → tk i → .ask 0 i r ∈ y.2 → calm en → en ≤ b.length + N.life → b.length + N.life / 5 ≤ en → Fit E w h a r en →
    ∃ d ρ, id d = i ∧ q d = r ∧ l0 d = b.length ∧ e d = en ∧ pay d = a ∧ Due d b ∧ (∀ u ≤ t, Seen y.1 u) ∧ Ph d y.1 t (fun g => sigOk E w [g]) 0 (.ask ρ) ∧
      ∀ co', U.word co' → ∃ z y', devB E w h.own r co' = some (.pay z 0, y') ∧ Pay.fits { z with src := a.src } a ∧ (∃ l, z.lab = some (true, l) ∧ named E w h.own a.src (true, l)) ∧ Yes d y' ∧ ∀ k ∈ keyOf E w z.src, h.own ∈ k.2.1
  /-- only an act makes a new txid -/
  old : ∀ {w h z n} co x m i r, Base w h → w.hosts[n]? = some h → Pre E w h x → U.word co → Le (feed E n co w x) z → Fin U E z → h.armed ≠ [] → h.grp = none → (∀ a g hd, x ≠ .act i a g hd) → .ask m i r ∈ (P.step h.st w.now co x).2 → (∃ a lg v, w.acts[i]? = some (.pay a false lg v)) → (w.first (P.about r)).isSome
/-- an act with a debt sends its press (afford => pick and build; resumed and unsigned) -/
def Opens (E : Env N) (w : World P) (h : Host P) (co : N.I) : In N P.Msg P.Req P.Rep → Prop
  | x@(.act i (.pay a false lg v) ag _) => ∀ en ∈ debt E w (slp w h) i (.pay a false lg v) ag, (h.own, i) ∈ w.means ∧ ∃ r, .ask 0 i r ∈ (P.step h.st w.now co x).2 ∧ Fit E w h a r en | _ => True
/-- When the user orders act id on host i: no request for it is open on that host, and every approval of it belongs to an earlier order. -/
def CleanL (w : World P) (i id : Nat) : Prop := ∀ r ∈ w.recs, r.id = id → (r.use = true ∨ r.ans = none ∧ r.pay.isSome → r.h = i → r.back = true) ∧ (r.yes = true → r.pay.isSome → r.round < w.told.count id)
end LedgerRules.HushGames
