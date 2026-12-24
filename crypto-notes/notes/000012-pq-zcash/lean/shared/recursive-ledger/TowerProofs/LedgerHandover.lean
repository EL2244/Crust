import TowerProofs.CertifiedOracleInduction
import SealedCellLedger.MaskBinding
/-! Hand-over to the witness-level ledger theorems, for the cell relation ERel with r signer rows. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
namespace TowerProofs
open SealedCell TowerField Leaf
/-- What an evidence item asserts: a cell fact e,
a digest of kind κ over further facts (slot values, lists, export trees), or a plain proposition. -/
inductive Fact | e (d : Dg) | dig (κ : ℕ) (y : Dg) | pure (P : Env → (Qy → Prop) → Prop)
/-- a digest of kind κ is taken under the key kn κ; its input m asserts the facts parts κ m -/
structure Schema where
  kn : ℕ → String
  parts : ℕ → List K → List Fact
  /-- what holds of hashed coins off their bad sets (fingerprints) -/
  Ax : Env → (Qy → Prop) → Prop
  /-- signer rows of a cell -/
  r : ℕ
section
variable (Γ : Schema) (E : Env) (Q : Qy → Prop)
inductive Fact.True : Fact → Prop
  | e {d} : ObjE E Q Γ.r d → True (.e d)
  | dig {κ m y} : Q (Γ.kn κ, m) → y = ev E (Γ.kn κ, m) → (∀ f ∈ Γ.parts κ m, True f) → True (.dig κ y)
  | pure {P} : P E Q → True (.pure P)
/-- All that a circuit, or a validator, may do with the facts prem that it imports. Only sem may use collision-freeness and Ax. -/
inductive Rule (prem : Fact → Prop) : Fact → Prop
  | prem {f} : prem f → Rule prem f
  | td {f} : Td E Q → Rule prem f
  | e {x w} : ERel E Γ.r x w → All Q (EQ E Γ.r x w) → Rule prem (.e (ev E x.Q))
  | pack {κ m} : (∀ f ∈ Γ.parts κ m, Rule prem f) → Q (Γ.kn κ, m) → Rule prem (.dig κ (ev E (Γ.kn κ, m)))
  | unpack {κ m f} : Rule prem (.dig κ (ev E (Γ.kn κ, m))) → Q (Γ.kn κ, m) → f ∈ Γ.parts κ m → Rule prem f
  | use {P f} : Rule prem (.pure P) → (P E Q → Rule prem f) → Rule prem f
  | refl {S : Fact → Prop} : (∀ f, S f → Rule prem f) → Rule prem (.pure fun E Q => ∀ f, S f → f.True Γ E Q)
  | sem {P} : (Inj E Q → Γ.Ax E Q → P E Q) → Rule prem (.pure P)
variable {Γ E Q}
theorem Fact.True.ip {d} (h : Fact.True Γ E Q (.e d)) : ObjE E Q Γ.r d := by cases h; assumption
theorem Fact.True.iu {P} (h : Fact.True Γ E Q (.pure P)) : P E Q := by cases h; assumption
theorem Rule.sound (J : Inj E Q) [X : _root_.Fact (Γ.Ax E Q)] {prem f} (h : ∀ f, prem f → f.True Γ E Q) (r : Rule Γ E Q prem f) : f.True Γ E Q := by
  induction r with
  | prem m => exact h _ m
  | td t => exact (J.td t).elim
  | e a b => exact .e (.inl ⟨_, _, a, b, rfl⟩)
  | pack _ q ih => exact .dig q rfl ih
  | unpack _ q m ih => cases ih with | dig q' e t => cases J.inj q q' rfl e; exact t _ m
  | use _ _ i k => exact k i.iu
  | refl _ ih => exact .pure ih
  | sem p => exact .pure (p J X.out)
variable (Γ E Q) (P : SealedCell.Par)
/-- SealedCell.Tx.OK with its rule on cell items replaced: the facts of the transaction follow natively from the facts Ev that the evidence asserts -/
structure TxOK (Ev : Fact → Prop) (x : Ctx) (tx : Tx) : Prop where
  c1 : tx.cells ≠ [] ∧ tx.cells.length ≤ 32 ∧ tx.pub.natAbs < 2 ^ 51 ∧ 4 * tx.phi P x < 2 ^ 51
  c2 : tx.h % 8 = 0 ∧ (∀ k, P.del k ≤ tx.h) ∧ tx.h + 11 ≤ x.length ∧ x.length ≤ tx.h + 64
  c3 : ∀ d ∈ tx.ds P x, Rule Γ E Q Ev (.e (ev E d.Q))
  tok : tx.j ≠ 0 → ∀ c ∈ tx.cells.head?, c.lk = ev E (tx.tokQ E P x)
  q : All Q (tx.Q E P x)
/-- chains that a validator accepts: SealedCell.Reach with TxOK in place of Tx.OK; freshness of nullifiers is tested natively (rule sem) or follows from evidence -/
inductive Accepted (Ev : Fact → Prop) : Led → Prop
  | init : Accepted Ev {}
  /-- a joiner starts from a state that the evidence vouches for -/
  | join {s} : Rule Γ E Q Ev (.pure fun E Q => Reach E P Q Γ.r s) → Accepted Ev s
  | tx {s} (tx : Tx) : Accepted Ev s → TxOK Γ E Q P Ev s.ctx tx → (nfs tx.cells).Nodup → (∀ y ∈ nfs tx.cells, Rule Γ E Q Ev (.pure fun _ _ => y ∉ s.filed)) →
      Accepted Ev { s with
        leaves := s.leaves ++ (outQ (tx.rung P s.ctx) (cms tx.cells)).map (ev E), filed := s.filed ++ nfs tx.cells,
        pool := s.pool - (tx.out P s.ctx + tx.rung P s.ctx), ext := s.ext + tx.pub, fees := s.fees + (tx.phi P s.ctx + tx.rung P s.ctx), acc := s.acc ++ [(s.ctx, tx)] }
  | openOnly {s} (xin xout : Nat) : Accepted Ev s → xout ≤ xin → Accepted Ev { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  | close {s} {carry : Nat} (mints : List (Nat × Dg)) (xout : Nat) (lay : Nat → Dg) (hash : Dg) : Accepted Ev s → s.ctx.length < 2 ^ 64 → mints.length ≤ 16 → (∀ m ∈ mints, m.1 < 2 ^ 51) →
      (xout : Int) + ((mints.map (·.1)).sum : Nat) + carry ≤ P.subsidy s.ctx.length + s.fees →
      (∀ i, lay i ∈ s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E) ∨ lay i = ev E emptyQ) → All Q (emptyQ :: (mintQ s.ctx.length 0 mints ++ treeQ E E.depth lay 0)) →
      Accepted Ev { s with
        ctx := s.ctx ++ [(tree E E.depth lay 0, hash)], leaves := s.leaves ++ (mintQ s.ctx.length 0 mints).map (ev E),
        pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := carry }
variable {Γ E Q P}
theorem Accepted.reach (J : Inj E Q) [_root_.Fact (Γ.Ax E Q)] {Ev s} (h : ∀ f, Ev f → f.True Γ E Q) (r : Accepted Γ E Q P Ev s) : Reach E P Q Γ.r s := by
  induction r with
  | init => exact .init
  | join r => exact (r.sound J h).iu
  | tx t _ o a b ih => exact .tx t ih ⟨o.c1, o.c2, fun d m => ((o.c3 d m).sound J h).ip, o.tok, o.q⟩ a fun y m => ((b y m).sound J h).iu
  | openOnly _ _ _ a ih => exact .openOnly _ _ ih a
  | close _ _ _ _ _ a b c d e f ih => exact .close _ _ _ _ ih a b c d e f
end

/-- The ledger's hashes as modes of the primitive. -/
structure Modes {In Out : Type} (σ : Sig In Out) (G : Type) where
  hp : Qy → OP In Out Dg
  /-- the inputs in use (registered key, length) -/
  dom : Qy → Prop
  nfm : Dg → Dg → Dg → Dg → OP In Out Mask
  T : Mask → Dg
  /-- the signature row, run on issued calls only (so not on a device's secret calls) -/
  Vf : (G → Prop) → Dg → Dg → (Nat → K) → Prop
  (alg depth : Nat)
  par : (In → Out) → SealedCell.Par
  /-- entries whose digest is zero or a constant that starts a chain -/
  zero : In × Out → Prop
  inj : ∀ {B p q d}, ¬ σ.Col B → (∀ e, B e → ¬ zero e) → dom p → dom q → p.1 = q.1 → (hp p).Runs B d → (hp q).Runs B d → p.2 = q.2
  nz : ∀ {B q}, dom q → q.1 = "st" ∨ q.1 = "td" → (hp q).Runs B Z → ∃ e, B e ∧ zero e
namespace Modes
variable {In Out G : Type} {σ : Sig In Out} (m : Modes σ G) (h : In → Out) (B : Log In Out) (Iss : G → Prop)
def env : Env := ⟨fun d l => (m.hp (d, l)).run h, m.T, fun a b c d => (m.nfm a b c d).run h, m.Vf Iss, m.alg, m.depth⟩
/-- evaluated: all calls of the mode are in the log -/
def Q (q : Qy) : Prop := m.dom q ∧ ∀ e ∈ (m.hp q).calls h, B e
theorem good (hc : ¬ σ.Col B) (hz : ∀ e, B e → ¬ m.zero e) : Inj (m.env h Iss) (m.Q h B) where
  inj a b c d := m.inj hc hz a.1 b.1 c (OP.runs_of_calls h _ a.2) (by have := OP.runs_of_calls h _ b.2; rwa [show (m.hp _).run h = _ from d.symm] at this)
  nz a b c := by
    have := OP.runs_of_calls h _ a.2
    rw [show (m.hp _).run h = _ from c] at this
    obtain ⟨e, x, y⟩ := m.nz a.1 b this; exact hz e x y
end Modes

variable {In Out G : Type} [Fintype Out] {σ : Sig In Out}
/-- The whole system: evidence tree, ledger hashes, and the facts that each statement asserts. -/
structure System (σ : Sig In Out) (G : Type) where
  t : Tree σ G
  m : Modes σ G
  Γ : Schema
  outs : Item t.N → Fact → Prop
  /-- the entry shows the call that the gate holds -/
  Hold : In × Out → G → Prop
  /-- the set-up calls (derived keys, format digests); all circuits and layouts may depend on them -/
  D0 : Finset (In × Out)
  /-- a law that every part of the primitive's graph obeys -/
  Law : Log In Out → Prop
  /-- bad cells of coins that are hashed outside any proof, read from the log below the input -/
  Extra : Log In Out → In × Out → Prop
namespace System
variable (s : System σ G)
/-- the log is part of a function, holds the set-up calls and the issued calls, no collision and no forbidden digest -/
structure Fn (B : Log In Out) (Iss : G → Prop) : Prop where
  fn : ∃ h : In → Out, ∀ e, B e → h e.1 = e.2
  d0 : ∀ e ∈ s.D0, B e
  iss : ∀ g, Iss g → ∃ e, B e ∧ s.Hold e g
  col : ¬ σ.Col B
  zero : ∀ e, B e → ¬ s.m.zero e
  law : s.Law B
  extra : ∀ e, B e → ¬ s.Extra (σ.Reach B (σ.W e.1)) e
/-- All hypotheses on circuits and IOPs. -/
structure Good (ε : ℝ) : Prop extends s.t.Good ε s.Fn where
  /-- export semantics: for every function h that answers the gates, each asserted fact follows by the rules from the live children's facts -/
  step : ∀ h B Iss it w, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → (s.t.N it.i).Valid it.x it.a w → s.t.Side B it → (∀ g ∈ (s.t.N it.i).gates it.x w, Iss g) →
    ∀ f, s.outs it f → Rule s.Γ (s.m.env h Iss) (s.m.Q h B) (fun f => ∃ k ∈ s.t.kids B it w, s.outs k f) f
  ax : ∀ h B Iss, (∀ e, B e → h e.1 = e.2) → s.Fn B Iss → s.Γ.Ax (s.m.env h Iss) (s.m.Q h B)
def Bad (ε : ℝ) (B : Log In Out) (e : In × Out) : Prop := s.t.Bad ε B e ∨ s.m.zero e ∨ s.Extra B e
/-- what a run leaves: the calls that got a certificate, the evidence, and the chain -/
structure Run where
  Iss : G → Prop
  its : List (Item s.t.N)
  c : Led
/-- A validator whose calls are in B accepts the chain with the evidence, all exports decided true
(under Fn, where a run of the byte-level verifier is an accepted transcript). -/
def Accepts (h : In → Out) (B : Log In Out) (r : s.Run) : Prop := (∀ g, r.Iss g → ∃ e, B e ∧ s.Hold e g) ∧
  (s.Fn B r.Iss → ∀ it ∈ r.its, s.t.Ok B it) ∧ Accepted s.Γ (s.m.env h r.Iss) (s.m.Q h B) (s.m.par h) (fun f => ∃ it ∈ r.its, s.outs it f) r.c
/-- the premises of all the witness theorems of the evidence tree; and every fact that follows from the evidence is true -/
def Witnessed (h : In → Out) (B : Log In Out) (r : s.Run) : Prop :=
  Inj (s.m.env h r.Iss) (s.m.Q h B) ∧ Reach (s.m.env h r.Iss) (s.m.par h) (s.m.Q h B) s.Γ.r r.c ∧
    ∀ f, Rule s.Γ (s.m.env h r.Iss) (s.m.Q h B) (fun f => ∃ it ∈ r.its, s.outs it f) f → f.True s.Γ (s.m.env h r.Iss) (s.m.Q h B)
variable {s} {ε : ℝ} {D : Finset (In × Out)} {h : In → Out} {r : s.Run}
theorem fn (hD : ¬ σ.Rb (s.Bad ε) D) (hh : ∀ e ∈ D, h e.1 = e.2) (d0 : s.D0 ⊆ D) (lw : s.Law (· ∈ D)) (a : s.Accepts h (· ∈ D) r) : s.Fn (· ∈ D) r.Iss :=
  ⟨⟨h, hh⟩, d0, a.1, fun c => hD (.inl c), fun e m z => hD (.inr ⟨e, m, .inr (.inl z)⟩), lw, fun e m z => hD (.inr ⟨e, m, .inr (.inr z)⟩)⟩
theorem of_der (g : s.Good ε) (fn : s.Fn (· ∈ D) r.Iss) (hh : ∀ e ∈ D, h e.1 = e.2)
    (a : s.Accepts h (· ∈ D) r) (d : ∀ it ∈ r.its, s.t.Der (· ∈ D) r.Iss it) : s.Witnessed h (· ∈ D) r :=
  have J := s.m.good h (· ∈ D) r.Iss fn.col fn.zero
  have : _root_.Fact _ := ⟨g.ax h _ _ hh fn⟩
  have k := fun f ⟨it, m, o⟩ => (d it m).mean (Mean := fun it => ∀ f, s.outs it f → f.True _ _ _)
    (fun it w v sd hg ih f o => (g.step h _ _ it w hh fn v sd hg f o).sound J fun f ⟨k, m, o⟩ => ih k m f o) f o
  ⟨J, a.2.2.reach J k, fun _ u => u.sound J k⟩
/-- a valid certificate on a call that was never issued, in the list that the extractor reads from the log -/
def Forged (rank : Item s.t.N → ℕ) (B : Log In Out) (r : s.Run) : Prop := ∃ it ∈ r.its, ∃ g ∈ s.t.walk B (rank it) it, s.t.V g ∧ ¬ r.Iss g
/-- The deterministic step: accepted chain ⇒ witnesses, or the bad database event, or a forgery. -/
theorem core (g : s.Good ε) {rank} (hr : s.t.Ranked s.Fn rank) (hh : ∀ e ∈ D, h e.1 = e.2) (d0 : s.D0 ⊆ D) (lw : s.Law (· ∈ D))
    (a : s.Accepts h (· ∈ D) r) : s.Witnessed h (· ∈ D) r ∨ σ.Rb (s.Bad ε) D ∨ Forged rank (· ∈ D) r := by
  by_contra n; rw [not_or, not_or] at n
  have f := fn n.2.1 hh d0 lw a
  exact n.1 (of_der g f hh a fun it m => (Tree.der_or_forge g.toGood (fun _ _ => .inl) n.2.1 f hr it (a.2.1 f it m)).resolve_right fun x =>
    n.2.2 ⟨it, m, x.walk g.toGood (fun _ _ => .inl) n.2.1 f hr _ le_rfl⟩)
theorem bad_density {p δ} (he : 0 ≤ ε) (hz : ∀ x, (#{y | s.m.zero (x, y)} : ℝ) ≤ p * Fintype.card Out)
    (hx : ∀ B x, (#{y | s.Extra B (x, y)} : ℝ) ≤ δ * Fintype.card Out) (B z) :
    (#{y | s.Bad ε B (z, y)} : ℝ) ≤ (ε + (p + δ)) * Fintype.card Out := by
  rw [add_mul, add_mul]
  refine le_trans ?_ (add_le_add (s.t.bad_density he B z) (add_le_add (hz z) (hx B z)))
  rw [← Nat.cast_add, ← Nat.cast_add]
  refine Nat.cast_le.mpr ((card_le_card fun y m => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
  simp only [mem_filter, mem_univ, true_and, mem_union] at m ⊢; exact m
variable (s) {Qy : Type} (I : Ideal Qy (In × Out)) (fw : I.Ω → In → Out) (D0 : Finset (In × Out)) (A : OP Qy (In × Out) s.Run)
/-- the run ends in an accepted chain that has no witnesses -/
def Win (ω : I.Ω) : Prop := s.Accepts (fw ω) (· ∈ I.log ω A D0) (A.run (I.ans ω)) ∧ ¬ s.Witnessed (fw ω) (· ∈ I.log ω A D0) (A.run (I.ans ω))
def Forges (rank : Item s.t.N → ℕ) (ω : I.Ω) : Prop := Forged rank (· ∈ I.log ω A D0) (A.run (I.ans ω))
variable {s I fw D0}
/-- The end statement, for any ideal primitive I with forward function fw. A = all parties (adversary, honest provers, devices, miners,
validators) as one program with at most Q calls after the set-up log D0. -/
theorem ledger (hfw : ∀ ω e, I.Gr ω e → fw ω e.1 = e.2) (hlw : ∀ ω B, (∀ e, B e → I.Gr ω e) → s.Law B)
    {u v : ℝ} {M Q : ℕ} (g : s.Good ε) {rank} (hr : s.t.Ranked s.Fn rank) (hu : 0 ≤ u) (hv : 0 ≤ v) (st : I.Step (σ.Rb (s.Bad ε)) M u v)
    (d0 : s.D0 ⊆ D0) (h0 : ¬ σ.Rb (s.Bad ε) D0) (hM : #D0 + Q ≤ M) (hQ : ∀ ω, (A.calls (I.ans ω)).length ≤ Q) :
    I.PrC D0 (fun ω => s.Win I fw D0 A ω ∧ ¬ s.Forges I D0 A rank ω) ≤ Q * (u + v * #D0) + v * (Q ^ 2 / 2) :=
  le_trans (I.PrC_mono fun ω m ⟨⟨a, n⟩, f⟩ => ((core g hr (fun e k => hfw ω e (I.log_gr ω A D0 (I.mem_con.mp m) e k)) (d0.trans (I.sub_log ω A D0))
    (hlw ω _ (I.log_gr ω A D0 (I.mem_con.mp m))) a).resolve_left n).resolve_right f) (I.bound hu hv st h0 hM A hQ)
omit [Fintype Out] in
theorem Witnessed.main {B} (w : s.Witnessed h B r) : type_of% (SealedCell.main w.1 w.2.1) := SealedCell.main w.1 w.2.1
omit [Fintype Out] in
theorem Witnessed.no_theft {B N log att a leak} (w : s.Witnessed h B r) :
    type_of% (SealedCell.no_theft (N := N) (log := log) (att := att) (a := a) (leak := leak) w.1 w.2.1) := SealedCell.no_theft w.1 w.2.1
end System
end TowerProofs
