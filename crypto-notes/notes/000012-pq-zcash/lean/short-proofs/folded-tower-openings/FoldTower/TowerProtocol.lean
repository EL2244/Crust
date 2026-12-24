import FoldTower.TowerDefinitions
/-! # The protocol -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels

/-- A public-coin protocol with clear messages and `h` folds left. A fold carries the slopes `s`, read
from earlier messages. It ends in checks `ok` and a claim `⟨w, g⟩ = cl`; `note` is any
record of the rounds so far, for later weights. -/
inductive Inner (F V : Type) [Field F] [AddCommGroup V] [Module F V] (τ : ℕ) : ℕ → Type 1
  | done (ok : Prop) (w : Dual F V) (cl : F) (note : ℕ) : Inner F V τ 0
  | send {h : ℕ} (Msg : Type) (next : Msg → Inner F V τ h) : Inner F V τ h
  | coin {h : ℕ} (ε : ℝ≥0) (Ch : Type) [Fintype Ch] (next : Ch → Inner F V τ h) : Inner F V τ h
  | fold {h : ℕ} (ε : ℝ≥0) (s : Fin τ → F) (next : F → Inner F V τ h) : Inner F V τ (h + 1)

/-- Its output: fold coins, checks, claim, last values. -/
structure Out (F V : Type) [Field F] [AddCommGroup V] [Module F V] (τ h : ℕ) where
  y : Fin h → F
  ok : Prop
  w : Dual F V
  cl : F
  vals : Fin τ → F
  note : ℕ

namespace Inner
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] {τ : ℕ}

/-- The rounds; `z` holds the row coordinates of the samples, `v` the values; folds err `ε` more. -/
def run (ε : ℝ≥0) : {h : ℕ} → Inner F V τ h → (Fin τ → Fin h → F) → (Fin τ → F) → Proto (Out F V τ h)
  | _, done ok w cl n, _, v => .done ⟨![], ok, w, cl, v, n⟩
  | _, send Msg next, z, v => .send Msg fun m => run ε (next m) z v
  | _, @coin _ _ _ _ _ _ _ e Ch _ next, z, v => .coin e Ch fun c => run ε (next c) z v
  | _, fold e s next, z, v => .coin (e + ε) F fun y =>
      (run ε (next y) (fun p => Fin.tail (z p)) fun p => v p + (y - z p 0) * s p).bind fun o =>
        .done ⟨Fin.cons y o.y, o.ok, o.w, o.cl, o.vals, o.note⟩

/-- All labels times `L`. -/
def times (L : ℕ) : {h : ℕ} → Inner F V τ h → Inner F V τ h
  | _, done ok w cl n => done ok w cl n
  | _, send Msg next => send Msg fun m => times L (next m)
  | _, @coin _ _ _ _ _ _ _ e Ch _ next => coin (L * e) Ch fun c => times L (next c)
  | _, fold e s next => fold (L * e) s fun y => times L (next y)

/-- The first fold uses the slopes `s`. -/
def First (s : Fin τ → F) : {h : ℕ} → Inner F V τ h → Prop
  | _, done .. => True
  | _, send _ next => ∀ m, First s (next m)
  | _, @coin _ _ _ _ _ _ _ _ _ _ next => ∀ c, First s (next c)
  | _, fold _ s' _ => s' = s

/-- Bad sets for the table `f`, off which a check fails or the claim is false. -/
def Sound (lag : Bool) : {h : ℕ} → Inner F V τ h → Tab h V → Prop
  | _, done ok w cl _, f => ¬ (ok ∧ w (f ![]) = cl)
  | _, send _ next, f => ∀ m, Sound lag (next m) f
  | _, @coin _ _ _ _ _ _ _ e Ch _ next, f =>
      ∃ bad : Ch → Prop, Pr bad ≤ e ∧ ∀ c, ¬ bad c → Sound lag (next c) f
  | _, fold e _ next, f =>
      ∃ bad : F → Prop, Pr bad ≤ e ∧ ∀ y, ¬ bad y → Sound lag (next y) (FoldTowerTests.fold lag y f)

/-- One quadratic round: the message is `(c₀, c₂)`, the claim fixes `c₁`. -/
def round (lag : Bool) (e : ℝ≥0) {h : ℕ} (s : Fin τ → F) (w : Dual F (Tab (h + 1) V)) (cl : F)
    (K : Dual F (Tab h V) → F → Inner F V τ h) : Inner F V τ (h + 1) :=
  send (F × F) fun m => fold e s fun y =>
    K (foldW lag y w) (m.1 + (if lag then cl - 2 * m.1 - m.2 else cl) * y + m.2 * y ^ 2)

/-- Rounds, each after its slopes. -/
def rounds (lag : Bool) (e : ℝ≥0) (n : ℕ) : (h : ℕ) → Dual F (Tab h V) → F → Inner F V τ h
  | 0, w, cl => done True (w.comp (LinearMap.pi fun _ => LinearMap.id)) cl n
  | h + 1, w, cl => send (Fin τ → F) fun s => round lag e s w cl (rounds lag e n h)
end Inner

/-- A level. `R = r + 1`; `a`, `j` and the way enter the labels only, but for the extra value. -/
structure Level (B F : Type) [Field B] [Field F] [Algebra B F] extends Code B F where
  (r τ t a j : ℕ)
  way : Way
  W : Submodule B (Tab (r + 1) F)
  Ξ : Type
  [finΞ : Fintype Ξ]
  z : Ξ → toCode.Pts τ (r + 1)
  Q : Type
  [finQ : Fintype Q]
  pts : Q → Fin t → Dom
  dec : (Dom → F) → Finset Dom → toCode.Row
  /-- Any record of the earlier record, folds, samples, `ζ`, points and merging weights. -/
  note : ℕ → (Fin (r + 1) → F) → (Fin τ → Fin ν → F) → F → Q → ∀ e, (Fin t ⊕ Fin τ ⊕ Fin e → F) → ℕ :=
    fun _ _ _ _ _ _ _ => 0
attribute [instance] Level.finΞ Level.finQ

/-- Merging coins for the equations `I`. -/
structure Merger (F I : Type) where
  Γ : Type
  [fin : Fintype Γ]
  cf : Γ → I → F
  m : ℕ
attribute [instance] Merger.fin

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

namespace Level
variable (lv : Level B F)
abbrev Table := Tab (lv.r + 1) lv.Row
def A : ℕ := lv.a + lv.r * lv.j
def L : ℕ := lv.way.L lv.n lv.k lv.a
noncomputable def η : ℝ≥0 := lv.way.η (Fintype.card F) lv.n lv.k lv.a (lv.r + 1)
noncomputable def ε : ℝ≥0 := lv.way.ε (Fintype.card F) lv.n lv.k lv.a lv.j (lv.r + 1)

/-- The hypotheses on one level. -/
def OK : Prop :=
  lv.k + (lv.r + 2) * lv.j ≤ lv.a ∧ lv.a ≤ lv.n ∧ lv.n * (lv.k - 1) < lv.a ^ 2 ∧
  Spread lv.pts ∧ lv.Decodes lv.dec ∧
  match lv.way with
  | .values D κ => 1 ≤ D ∧ lv.Kills lv.z κ
  | .unique => lv.τ = 0 ∧ lv.n + lv.k ≤ 2 * lv.a
  | .count ω d₁ d₂ => lv.τ = 0 ∧ lv.j = 0 ∧ Star lv.n lv.k lv.a ω d₁ d₂

/-- Messages and coins of the first step; columns are parsed into the format. -/
structure Commit where
  U : lv.Dom → lv.W
  ξ : lv.Ξ
  (v s : Fin lv.τ → F)

/-- What is handed down: folded word, last coordinates and values, claim, folds, record. -/
structure Hand where
  word : lv.Dom → F
  zc : Fin lv.τ → Fin lv.ν → F
  vals : Fin lv.τ → F
  w : Dual F lv.Row
  cl : F
  y : Fin (lv.r + 1) → F
  note : ℕ

variable {lv}
def Commit.hand (cm : lv.Commit) (o : Out F lv.Row lv.τ (lv.r + 1)) : lv.Hand :=
  ⟨fun x => foldAll lv.lag o.y (cm.U x), fun p => (lv.z cm.ξ p).2, o.vals, o.w, o.cl, o.y, o.note⟩

def Hand.Valid (p : lv.Hand) (g : lv.Row) : Prop :=
  p.w g = p.cl ∧ (∀ i, lv.ext (p.zc i) g = p.vals i) ∧ lv.A ≤ #(lv.fitRow g p.word)

/-- `2^R` unique decodings on `S(g, U_y)`. -/
noncomputable def Commit.extract (cm : lv.Commit) (p : lv.Hand) (g : lv.Row) : lv.Table :=
  fun b => lv.dec (fun x => (cm.U x).1 b) (lv.fitRow g p.word)

variable (lv)
/-- The first two steps, then any proof `next` about the row. The statement follows the first step. -/
noncomputable def proto {St : Type} (π : lv.Commit → St → Inner F lv.Row lv.τ (lv.r + 1))
    (next : lv.Hand → Proto (Outcome Unit lv.Row)) : Proto (Outcome (lv.Commit × St) lv.Table) :=
  .send (lv.Dom → lv.W) fun U => .coin lv.η lv.Ξ fun ξ =>
  .send ((Fin lv.τ → F) × (Fin lv.τ → F) × St) fun m =>
    let cm : lv.Commit := ⟨U, ξ, m.1, m.2.1⟩
    ((π cm m.2.2).run lv.ε (fun p => (lv.z ξ p).1) cm.v).bind fun o =>
    (next (cm.hand o)).bind fun o' =>
      .done ⟨(cm, m.2.2), o.ok ∧ o'.accept, o'.extracted.map (cm.extract (cm.hand o))⟩

/-- Equations: points, values, and `e` extra values. -/
abbrev Eqs (e : ℕ) := Fin lv.t ⊕ Fin lv.τ ⊕ Fin e
/-- A record of the coins so far, and the merged left side. -/
abbrev Side := ℕ × (lv.Row → F)

variable {lv}
/-- Left sides, as functions of the row. -/
noncomputable def Hand.lhs (p : lv.Hand) {e : ℕ} (ζ : F) (q : lv.Q) (g : lv.Row) : lv.Eqs e → F
  | .inl i => ev (lv.poly g) (lv.pts q i)
  | .inr (.inl i) => lv.ext (p.zc i) g
  | .inr (.inr _) => (lv.poly g).eval ζ
def Hand.rhs (p : lv.Hand) {e : ℕ} (u : F) (q : lv.Q) : lv.Eqs e → F
  | .inl i => p.word (lv.pts q i)
  | .inr (.inl i) => p.vals i
  | .inr (.inr _) => u

/-- The fourth step, first round: points and merging coins; `K` receives the merged left side and value. -/
noncomputable def Hand.points {V : Type} [AddCommGroup V] [Module F V] {τ h e : ℕ} (p : lv.Hand) (L : ℕ)
    (M : Merger F (lv.Eqs e)) (ζ u : F) (K : lv.Side → F → Inner F V τ h) : Inner F V τ h :=
  .coin (ptsErr (Fintype.card F) lv.n lv.A lv.t L M.m) (lv.Q × M.Γ) fun c =>
    K (lv.note p.note p.y p.zc ζ c.1 e (M.cf c.2), fun g => p.w g + ∑ i, M.cf c.2 i * p.lhs ζ c.1 g i)
      (p.cl + ∑ i, M.cf c.2 i * p.rhs u c.1 i)

/-- The extra value, if `L > 1`. -/
noncomputable def extra (lv : Level B F) {V : Type} [AddCommGroup V] [Module F V] {τ h : ℕ} (L : ℕ)
    (K : F → F → Inner F V τ h) : Inner F V τ h :=
  if 1 < L then .coin (zetaErr (Fintype.card F) lv.k L) F fun ζ => .send F (K ζ) else K 0 0
end Level

/-- Weights extend from rows to all tables in any way, which may depend on the record. -/
def Extends {R T : Type} [AddCommGroup R] [Module F R] [AddCommGroup T] [Module F T] (lay : R → T)
    (wt : ℕ × (R → F) → Dual F T) : Prop := ∀ n (w : Dual F R) g, wt (n, w) (lay g) = w g

/-- What follows a level: the clear row, laid out in `N` variables; a next level; or any other proof. -/
inductive Tower : Level B F → Type 1
  | clear {lv : Level B F} (M : Merger F (lv.Eqs 0)) (lag : Bool) (N : ℕ) (lay : lv.Row → Tab N F)
      (wt : lv.Side → Dual F (Tab N F)) : Tower lv
  | step {lv : Level B F} (lv' : Level B F) (M : Merger F (lv.Eqs (if 1 < lv'.L then 1 else 0)))
      (lay : lv.Row →ₗ[F] lv'.Table) (wt : lv.Side → Dual F lv'.Table) (rest : Tower lv') : Tower lv
  | other {lv : Level B F} (next : lv.Hand → Proto (Outcome Unit lv.Row)) : Tower lv

namespace Tower
/-- The third and fourth steps and all later levels. -/
noncomputable def after : {lv : Level B F} → Tower lv → lv.Hand → Proto (Outcome Unit lv.Row)
  | lv, clear M lag N lay wt, p => .send lv.Row fun g =>
      ((p.points 1 M 0 0 fun w cl => Inner.rounds (τ := 0) lag (2 / Fintype.card F) w.1 N (wt w) cl).run 0
        ![] ![]).bind fun o => .done ⟨(), o.w (foldAll lag o.y (lay g)) = o.cl, some g⟩
  | lv, step lv' M lay wt rest, p =>
      (lv'.proto (fun cm (_ : Unit) => lv.extra lv'.L fun ζ u => p.points lv'.L M ζ u fun w cl =>
          Inner.round lv'.lag (lv'.L * (2 / Fintype.card F)) cm.s (wt w) cl
            (Inner.rounds lv'.lag (lv'.L * (2 / Fintype.card F)) w.1 lv'.r)) (after rest)).bind fun o =>
        .done ⟨(), o.accept, o.extracted.map (Function.invFun lay)⟩
  | _, other next, p => next p

/-- The hypotheses on all later levels. -/
def OK : {lv : Level B F} → Tower lv → Prop
  | _, clear M _ _ lay wt => Merge M.cf M.m ∧ Extends lay wt
  | _, step lv' M lay wt rest => lv'.OK ∧ Merge M.cf M.m ∧ Function.Injective lay ∧
      (∀ f, lv'.InFormat lv'.W f ↔ ∃ g, lay g = f) ∧ Extends lay wt ∧ OK rest
  | _, other next => ∀ p, (next p).Doomed fun _ => p.Valid
end Tower

/-! ## Completeness -/

/-- A prover who holds `f` passes `Π` and sends the true slopes. -/
def Code.Honest (c : Code B F) {τ : ℕ} : {h : ℕ} → Inner F c.Row τ h → c.Pts τ h → Tab h c.Row → Prop
  | _, .done ok w cl _, _, f => ok ∧ w (f ![]) = cl
  | _, .send _ next, z, f => ∃ m, Honest c (next m) z f
  | _, @Inner.coin _ _ _ _ _ _ _ _ _ _ next, z, f => ∀ ch, Honest c (next ch) z f
  | _, .fold _ s next, z, f => (∀ p, s p = c.val (c.rest z p) (slope c.lag f)) ∧
      ∀ y, Honest c (next y) (c.rest z) (fold c.lag y f)

/-- All equations hold for `g`, at every point. -/
def Level.Hand.Perfect {lv : Level B F} (p : lv.Hand) (g : lv.Row) : Prop :=
  p.w g = p.cl ∧ (∀ i, lv.ext (p.zc i) g = p.vals i) ∧ ∀ x, ev (lv.poly g) x = p.word x

/-- The hypotheses of completeness. -/
def Tower.Fits : {lv : Level B F} → Tower lv → Prop
  | _, .clear _ _ _ lay wt => Extends lay wt
  | _, .step lv' _ lay wt rest => (∀ g, lv'.InFormat lv'.W (lay g)) ∧ Extends lay wt ∧ Fits rest
  | _, .other next => ∀ p g, p.Perfect g → (next p).Complete Outcome.accept
end FoldTowerTests
