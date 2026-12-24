import NodeHiding.StepPrograms
import NodeHiding.OperationsBranch
import PrunedLedger.PairedMoves
import Ledger.KeyTable
/-! The game 𝒢* on bytes. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding NodeHiding
open PrunedLedger (Params Scheme Pair Reply Rec Hon Box Env Form Chain Note Inst Wit Call Hash AdvBox)

/-- The adversary (H is fixed, so it needs no calls).  A move comes with objects o for its blocks; a release
also shows the records and the result of its last step.  wit: the clear values of a mint (Box.addV). -/
inductive AdvB (U : ℕ) (Bk Ans : Type) | out (b : Bool)
  | wit (x : Inst) (w : Wit) (D : List Call) (k : AdvB U Bk Ans)
  | move (m : Pair U) (o : Bk) (k : Reply → Option Ans → AdvB U Bk Ans)

variable {U : ℕ} (P : Params) (S : Scheme ℕ)
/-- commitments of the listed notes -/
def cmOf (H : Hash ℕ) : List (Note ℕ) → Note ℕ → ℕ
  | [] => fun _ => 0
  | N :: l => fun x => if x = N then H .cm [H .own [N.rcm, N.pk], N.ψ, N.v] else cmOf H l x
/-- the pair counts, proofs apart: names, verdicts by plans, the rules of the model, mints, and the condition on transparent inputs -/
def Counts (R : Rec U) (B : Box) (cm : Note ℕ → ℕ) (m : Pair U) : Prop :=
  (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧ R.verdict P false cm m = R.verdict P true cm m ∧
    R.FairOn P (PrunedLedger.Passing P R B) cm m
/-- what hosts hold; and the devices' signature on the plan that a move releases -/
def host (E : Env U ℕ) : Env U ℕ := {E with sk := fun _ => 0}
def sigOf (E : Env U ℕ) (h : Hon U ℕ) : Pair U → ℕ
  | .release p .. => (h.plans[p]?.map (·.sig P S E)).getD 0 | _ => 0

/-- tests of a form by the hosts of side s -/
abbrev Test (U : ℕ) := Bool → Env U ℕ → Hon U ℕ → Rec U → (Note ℕ → ℕ) → Form → Prop
def words (Y : Form) : List ℕ := Y.eff.A ++ (Y.shows ++ [Y.cms])
/-- all honest hashes that were shown, tx and anchors apart -/
def Seen (R : Rec U) (s : Bool) (v : ℕ) : Prop := R.Shown v ∨ (∃ r ∈ R.rels, v ∈ r.2.eff.A) ∨
  (∃ o ∈ R.opened, v = o.ψ ∨ v = o.rcm) ∨ ∃ x ∈ R.pks, (∃ a k, x.1 s = .pk a k) ∧ v = x.2
def OpenCm (H : Hash ℕ) (R : Rec U) (s : Bool) (v : ℕ) : Prop :=
  ∃ p i x, R.plain s (.out p i) = some x ∧ v = (x.tri H).cm H
def Unlike (E : Env U ℕ) (h : Hon U ℕ) (R : Rec U) (Y : Form) : Prop :=
  ∃ r ∈ R.rels, R.tx r.2.eff = R.tx Y.eff ∧ ¬ (Y.eff = r.2.eff ∧ PrunedLedger.Terms P E h r.1 Y)
/-- the test for stray forms -/
def stray : Test U := fun s E h R cm Y => Y.pairs ≠ [] ∧ ((¬ R.Released Y ∧ ∃ v ∈ words Y,
  (Seen R s v ∧ ∀ t, ∀ x ∈ (R.outs t).filterMap (R.plain t), cm x ≠ v) ∨ OpenCm E.H R s v) ∨ Unlike P E h R Y)
/-- a test that catches less than stray: enough for the bound between the two sides; a test that catches more is still covered by stray_form -/
def narrow : Test U := fun _ E h R cm Y => R.Foreign cm Y ∨
  Y.pairs ≠ [] ∧ ∃ r ∈ R.rels, R.tx r.2.eff = R.tx Y.eff ∧ ¬ PrunedLedger.Terms P E h r.1 Y
def wide : Test U := fun s E h R _ Y => Y.pairs ≠ [] ∧
  ((¬ R.Released Y ∧ ∃ v ∈ words Y, Seen R s v ∨ OpenCm E.H R s v) ∨ Unlike P E h R Y)
def none' : Test U := fun _ _ _ _ _ _ => False

/-- a last step: number of the release (the name of its new os₁), root, input, hk and cw, os₂ -/
abbrev Rq (Q : ℕ) (St X Str Os : Type) := Fin Q × St × X × (Str × Str) × Os
/-- how a run ends: an output, the event of P_stop, or a form Y of the move m with the objects o -/
inductive End (U : ℕ) (Bk : Type) | bit (b : Bool) | stop
  | found (R : Rec U) (h : Hon U ℕ) (m : Pair U) (o : Bk) (Y : Form)
def End.is {Bk} (b : Bool) : End U Bk → Bool | .bit a => a == b | _ => false
def End.isStop {Bk} : End U Bk → Bool | .stop => true | _ => false
def End.isFound {Bk} : End U Bk → Bool | .found .. => true | _ => false

/-- Registry and hosts.  in ∈ X holds τ, statement and input.  inner: all inner steps, on any coins ξ; they read
what hosts hold and the signature on the plan. -/
structure World (U Q : ℕ) (Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type) where
  T : Tau → Two St In D₁ D₂ Pt Rc Ob
  dec : X → Tau × St × In
  chk : Tau → Pair U → Bk → Prop          -- all blocks of the named chains pass Check
  stm : Form → ℕ → St                     -- id and root from form and anchor
  coins : Law Ξ
  inner : Tau → Ξ → Env U ℕ → Hon U ℕ → Fin Q → Pair U → Bk → ℕ → X × (Str × Str) × Os
  Fn : Td → Tau
  base : Td → Law (Option (St → In))      -- Sim's inputs: base and trapdoor; none: making the base fails
  A : Tau → AdvB U Bk (List Rc × Option Ob)

variable {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
namespace World
def ok (τ : Tau) (q : Rq Q St X Str Os) : Prop :=
  ∃ i, w.dec q.2.2.1 = (τ, q.2.1, i) ∧ (w.T τ).Valid q.2.1 i
/-- Side s of the game, halted at a last step without valid input (if hv) and at the first form that meets g; the
output is v of the end.  A pair that does not count, and release number Q + 1, end the game with output false. -/
def byte {Out : Type} (hv : Prop) (g : Test U) (s : Bool) (v : End U Bk → Out) (τ : Tau) (ξ : Ξ) (E : Env U ℕ) :
    AdvB U Bk (List Rc × Option Ob) → Rec U → Hon U ℕ → Box → ℕ →
      Adv Unit Unit (Rq Q St X Str Os) (List Rc × Option Ob) Out
  | .out b, _, _, _, _ => .done (v (.bit b))
  | .wit x y D k, R, h, B, n => byte hv g s v τ ξ E k R h (B.addV P E.H x y D) n
  | .move m o k, R, h, B, n =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := PrunedLedger.moveR P S E h B (m.move s)
    if ¬ (w.chk τ m o ∧ Counts P R B cm m) then .done (v (.bit false))
    else match m.chains.flatten.flatten.find? fun Y => g s (host E) h R cm Y with
      | some Y => .done (v (.found R h m o Y))
      | none => match r.1 with
        | .form Y an => if hn : n < Q then
            let q := (⟨n, hn⟩, w.stm Y an, w.inner τ ξ (host E) h ⟨n, hn⟩ m o (sigOf P S E h m))
            if hv ∧ ¬ w.ok τ q then .done (v .stop)
            else .req q fun a => byte hv g s v τ ξ E (k r.1 (some a)) (R.after m r.1) r.2.1 r.2.2 (n + 1)
          else .done (v (.bit false))
        | _ => byte hv g s v τ ξ E (k r.1 none) (R.after m r.1) r.2.1 r.2.2 n

/-- ℬ: runs 𝒜 and Check, and answers releases by a; no extractor -/
def prog (τ : Tau) (a : Fin Q → St → List Rc × Option Ob) : AdvB U Bk (List Rc × Option Ob) → ℕ → AdvBox U
  | .out b, _ => .out b
  | .wit x y D k, n => .boxV x y D (prog τ a k n)
  | .move m o k, n => if w.chk τ m o then .move m fun r => match r with
      | .form Y an => if hn : n < Q then prog τ a (k r (some (a ⟨n, hn⟩ (w.stm Y an)))) (n + 1) else .out false
      | _ => prog τ a (k r none) n
    else .out false

variable (N : ℕ) [NeZero N] (H : Hash ℕ) {ν : Type} [Finite ν] (atom : ℕ → ν) (cap : ℕ)
/-- the game over attempts, for τ, seeds ρ and coins ξ -/
def tree {Out : Type} (hv : Prop) (g : Test U) (s : Bool) (v : End U Bk → Out) (ω : Tau × (ν → Fin N) × Ξ) :=
  steps (fun q => (w.T ω.1).res q.2.1) (List.finRange cap)
    (w.byte P S hv g s v ω.1 ω.2.2 (PrunedLedger.envR S (KeyedHops.om H fun i => ω.2.1 (atom i))) (w.A ω.1)
      (.init (·.tx H)) ⟨[], [], []⟩ ⟨[], []⟩ 0)
def draw (μ : Law Tau) : Law (Tau × (ν → Fin N) × Ξ) :=
  μ.bind fun τ => (unif (ν → Fin N)).bind fun ρ => w.coins.map fun ξ => (τ, ρ, ξ)
/-- the game as a Side: each release names a new hidden os₁ -/
def side (μ : Law Tau) (hv : Prop) (g : Test U) (s : Bool) (v : End U Bk → Bool) :
    Side (Tau × (ν → Fin N) × Ξ) Unit Unit (Rq Q St X Str Os × Fin cap) Rc (Fin Q) Str Os X cap :=
  ⟨w.draw N μ, w.tree P S N H atom cap hv g s v, id, fun _ => 2, fun q => q.1.1, fun q => q.1.2.2.2.1,
    fun q => q.1.2.2.2.2, Prod.snd, fun q => q.1.2.2.1⟩
def att (x : X) := (w.T (w.dec x).1).att (w.dec x).2.1 (w.dec x).2.2

/-- Sim's draws: one set for each release and attempt -/
abbrev Tape (Q cap : ℕ) (D₁ D₂ : Type) := Fin Q × Fin cap → D₁ × D₂
def sim (τ : Tau) (base : St → In) (F : Tape Q cap D₁ D₂) (n : Fin Q) (st : St) (i : Fin cap) : Rc :=
  (w.T τ).att st (base st) (F (n, i)).1 (F (n, i)).2
/-- ℬ on its coins -/
def B (td : Td) (base : St → In) (F : Tape Q cap D₁ D₂) : AdvBox U :=
  w.prog (w.Fn td) (fun n st => stepD ((w.T (w.Fn td)).res st) (w.sim cap (w.Fn td) base F n st) (List.finRange cap))
    (w.A (w.Fn td)) 0
variable [Finite Td] [Nonempty Td] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
/-- mean over ℬ's coins td, base, tape; 0 where making the base fails -/
def mean (f : Td → (St → In) → Tape Q cap D₁ D₂ → ℝ) : ℝ :=
  (unif Td).E fun td => (w.base td).E fun o => o.elim 0 fun base => (unif _).E (f td base)
/-- the two hiding bounds under the planted string -/
structure Hides (δ₁ δ₂ : ℝ) : Prop where
  two : ∀ td, ∃ L₁ L₂, (w.T (w.Fn td)).Ok L₁ L₂ δ₁ δ₂
  base : ∀ td i, (w.base td).w (some i) ≠ 0 → ∀ st, (w.T (w.Fn td)).Valid st (i st)

variable {cap} {Wd Dg Seed Sd Tb Key : Type} (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Tau] [Nonempty Tau] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed]
  [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
/-- the chance that the end of 𝒢* (uniform τ, seeded last steps) meets v -/
def pr0 (hv : Prop) (g : Test U) (s : Bool) (v : End U Bk → Bool) : ℝ :=
  ((w.side P S N H atom cap (unif Tau) hv g s v).real R w.att).w true
/-- Bounds on the terms, for the worse side.  The distinguishers run the halted game once.  star: 𝓜 outputs. -/
structure Terms (g : Test U) (prf col prg stop star : ℝ) : Prop where
  prf : ∀ s b, (w.side P S N H atom cap (unif Tau) True g s (End.is b)).prfs R w.att ≤ prf
  col : ∀ s b, (w.side P S N H atom cap (unif Tau) True g s (End.is b)).col R w.att ≤ col
  prg : ∀ s b, NodeHiding.prg w.Fn (fun τ => (w.side P S N H atom cap (ret τ) True g s (End.is b)).fresh R w.att) ≤ prg
  stop : ∀ s, w.pr0 P S N H atom R True none' s End.isStop + ((unif Td).bind w.base).w none ≤ stop
  star : ∀ s, w.pr0 P S N H atom R True g s End.isFound ≤ star
end World
end WalkPrivacy
