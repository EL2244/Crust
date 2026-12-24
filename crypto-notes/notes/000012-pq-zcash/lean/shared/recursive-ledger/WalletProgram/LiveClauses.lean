import WalletProgram.RunUniverse
/-! LIVE clause by clause; what the screen clause needs of a program. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N} (E : Env N) (w : World P)
def owedA (h : Host P) : Prop := h.able E w = true ∧ need P w.best.length ≤ h.fair ∧ N.pace ≤ h.passes ∧ h.born < w.best.length
/-- a screen at a tip of most work -/
def liveS (h : Host P) : Prop := owedA E w h → (h.shown.any (fun s => s.1 == P.tip h.st && h.beat ≤ s.2.1) && (w.chain (P.tip h.st)).any (weight · == weight w.best)) = true
/-- the roster is kept -/
def liveR (h : Host P) : Prop := owedA E w h → (h.grp.all fun g => (w.vault.lookup (h.own, g)).isSome || (h.g E).any fun G => (h.on.eraseDups.filterMap (h.who E)).length < G.mem.length) = true
/-- the debt of one act -/
def liveD (h : Host P) (a : Arm N) : Prop := ∀ e ∈ a.owe, h.able E w = true → w.best.length + N.life / 5 ≤ e → w.best.length ≤ a.t0 + if a.top = 0 then P.bound.1 else 2 * P.bound.1 / 3
/-- mined chains C, best b -/
structure Cx (U : Univ P) (C : List (Chain N)) (b : Chain N) : Prop where
  (ch : ∀ c ∈ C, U.ch c) (uq : ∀ a b, U.ch a → U.ch b → tipOf a = tipOf b → a = b) (sfx : ∀ e ∈ C, ∀ d, d <:+ e → d ∈ C) (best : b ∈ C) (deep : ∀ e ∈ C, e.drop N.fin <:+ b) (long : ∀ e ∈ C, e.length ≤ b.length)
def Heard (U : Univ P) (C : List (Chain N)) : In N P.Msg P.Req P.Rep → Prop
  | .net _ hs _ m => U.msg m ∧ ∀ y ∈ hs, ∃ b c, b :: c ∈ C ∧ N.hdr b = y | _ => True
def Shows (os : List (Out N P.Get P.Req P.Job)) (t : N.I) : Prop := ∃ a b c d, .show t a b c d ∈ os
def netIn (y : List N.Hdr × List N.Pf × P.Msg) : In N P.Msg P.Req P.Rep := .net 0 y.1 y.2.1 y.2.2
/-- V: the view is true (clock at least t). G: so is the engine, n blocks are read, if the keys are or will be k. Lit: holds c, synced in this life. Warm: heard or waived lately. On: would show now. -/
structure Sync (U : Univ P) : Type 1 where
  (K : Type) (key : P.St → Option K) (cfg : P.St → Cfg N)
  (V : List (Chain N) → Nat → P.St → Prop) (F : List (Chain N) → P.File → Prop) (G : List (Chain N) → K → P.St → Nat → Prop)
  (Lit : P.St → Chain N → Prop) (Warm On : P.St → Nat → Prop) (Cur : P.St → P.Get → Prop) (Aim : Chain N → P.St → P.Get → Nat → Prop) (Fine : Chain N → Prop)      -- Fine: the host can read the chain
  par : 2 ≤ P.bound.1 ∧ 0 < P.bound.2 ∧ 0 < N.pace
  wt : ∀ {a b}, U.ch a → U.ch b → (weight a ≤ weight b ↔ a.length ≤ b.length)
  mono : ∀ {C D t u}, C ⊆ D → t ≤ u → (∀ s, V C t s → V D u s) ∧ (∀ f, F C f → F D f) ∧ ∀ k s n, G C k s n → G D k s n
  disk : ∀ {C t s}, V C t s → ∀ f ∈ (P.disk s).1, F C f
  boot : ∀ {C b} g fs a r, Cx U C b → (∀ f ∈ fs, F C f) → let y := P.boot g fs a r; V C 0 y.1 ∧ key y.1 = none ∧ cfg y.1 = g ∧ (∀ t, ¬Shows y.2 t) ∧ (a = P.adv0 → ∀ k, G C k y.1 0) ∧
    ∀ k s n t, V C t s → G C k s n → (∀ j ∈ key s, j = k) → (cfg s).grp = g.grp → (cfg s).born = g.born → (fs, a) = P.disk s → ∃ m, n ≤ m + P.bound.2 ∧ G C k y.1 m
  le : ∀ {C b t s}, Cx U C b → V C t s → ∀ k n, G C k s n → n ≤ b.length ∧ (n = b.length → b ≠ [] → (key s).isSome → ∃ c ∈ C, c.length = n ∧ Lit s c) ∧ ∀ c, Lit s c → (key s).isSome ∧ c.length ≤ n
  lit : ∀ {s c}, Lit s c → P.tip s = tipOf c ∧ ∀ t, Warm s t → young c t = true → (cfg s).upto = 0 ∨ c.length + 1 < (cfg s).upto → On s t
  heard : ∀ {C b} x, Cx U C b → (∀ y ∈ (P.serve b x).1 ++ (P.news b).1, ∃ a c, a :: c ∈ C ∧ N.hdr a = y) ∧ (P.serve b x).2.1 = []
  step : ∀ {C b t s} co x, Cx U C b → V C t s → U.st s → Heard U C x → let y := P.step s t co x
    V C t y.1 ∧ cfg y.1 = cfg s ∧ ((key s).isSome → key y.1 = key s) ∧ ∀ k n, G C k s n → (∀ j ∈ key y.1, j = k) →
      (∃ m, n ≤ m ∧ G C k y.1 m ∧ ∀ g j, Aim b s g j → x = netIn (P.serve b g) → min b.length (j + P.bound.2 + N.life + 1) ≤ m) ∧ (∀ u, Shows y.2 u → On y.1 t ∧ Warm y.1 t ∧ ∃ c ∈ C, Lit y.1 c ∧ u = tipOf c) ∧ (Warm s t → Warm y.1 t) ∧
      ((key y.1).isSome → (∃ g, .get 0 g ∈ y.2 ∧ Cur y.1 g) ∨ x ≠ .tick ∧ (key s).isSome ∧ ∀ g, Cur s g → Cur y.1 g) ∧
      (∀ g j, Aim b s g j → (x = netIn ((P.news b).1, [], (P.news b).2) ∨ ∃ u, x = netIn (P.serve b u)) → Aim b y.1 g j) ∧
      (∀ c, Lit s c → (∃ d ∈ C, c.length < d.length ∧ Lit y.1 d) ∨ Lit y.1 c ∧ (On s t ∨ x = .stale ∧ ((cfg s).upto = 0 ∨ c.length + 1 < (cfg s).upto) → On y.1 t)) ∧ (On s t → x = .look → ∃ u, Shows y.2 u)
  aim : ∀ {C b t k s n g}, Cx U C b → V C t s → G C k s n → (key s).isSome → Cur s g → Fine b → Aim b s g n
/-- each chain that was the best when mined has F -/
def Leads (F : Chain N → Prop) : Prop := ∀ l c r, w.chains = l ++ c :: r → (∀ d ∈ l, weight d < weight c) → F c
/-- from the key phase: keys arrive in pace passes; one owner, group and birthday, one key -/
def KeyedL {K} (key : P.St → Option K) : Prop := (∀ h ∈ w.hosts, h.able E w = true → N.pace ≤ h.passes → (key h.st).isSome) ∧
  ∀ h ∈ w.snaps, ∀ g ∈ w.snaps, (h.own, h.grp, h.born) = (g.own, g.grp, g.born) → ∀ k ∈ key h.st, ∀ j ∈ key g.st, k = j
end LedgerRules.HushGames
