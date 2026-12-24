import NodeHiding.StepPrograms
import Ledger.FixedHashTheorem
/-! The games on bytes, over the wallets of the ledger model. -/
open Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
open PrunedLedger (Params Scheme Pair Reply Rec Hon Box Env Form Chain Note Inst Wit Call Hash Adv2)

/-- The adversary (H is fixed, so it needs no calls).  A move comes with objects o for its blocks; a release
also shows the records and the result of its last step.  wit: calls D that compute the values of a statement V_j, as ℰ
and the decoder give them, or the leaf of a mint (Box.addV); only halts read them. -/
inductive AdvB (U : ℕ) (Bk Ans : Type) | out (b : Bool)
  | wit (x : Inst) (w : Wit) (D : List Call) (k : AdvB U Bk Ans)
  | move (m : Pair U) (o : Bk) (k : Reply → Option Ans → AdvB U Bk Ans)

variable {U : ℕ} (P : Params) (S : Scheme ℕ)
/-- the chains that a pair of moves names -/
def chains : Pair U → List Chain
  | .credit x => [(x false).2.2.2, (x true).2.2.2] | .release _ ch _ _ => [ch] | _ => []
/-- commitments of the listed notes -/
def cmOf (H : Hash ℕ) : List (Note ℕ) → Note ℕ → ℕ
  | [] => fun _ => 0
  | N :: l => fun x => if x = N then H .cm [H .own [N.rcm, N.pk], N.ψ, N.v] else cmOf H l x
/-- the pair agrees as the model asks (Rec.Fair) when all statements of its chains are taken as recorded -/
def Agree (R : Rec U) (cm : Note ℕ → ℕ) (m : Pair U) : Prop :=
  (∀ t, ∀ N ∈ R.names t m, (R.note t N).isSome) ∧ R.verdict P false cm m = R.verdict P true cm m ∧
    ∃ B, R.Fair P B cm m
/-- halts: at a last step without valid input, and at a form of a named chain -/
structure Halt (U : ℕ) where
  v : Prop
  f : Rec U → (Note ℕ → ℕ) → Box → Form → Prop
def Halt.or (a b : Halt U) : Halt U := ⟨a.v ∨ b.v, fun R cm B Y => a.f R cm B Y ∨ b.f R cm B Y⟩
def never : Halt U := ⟨False, fun _ _ _ _ => False⟩
def invalid : Halt U := ⟨True, fun _ _ _ _ => False⟩
/-- splice: the form holds a handle and copies no earlier release (Rec.Splice) -/
def splice : Halt U := ⟨False, fun R cm _ Y => R.Splice cm Y⟩
/-- unrecorded: some V_j of the form, anchor apart, was not released and got no arguments that hash to its values;
or the entry is a mint whose clear values were not handed over -/
def unrec : Halt U := ⟨False, fun _ _ B Y => ¬ PrunedLedger.Recorded P B Y⟩
/-- splice beside mints: a mint whose clear values were handed over is no splice -/
def spliceM : Halt U := ⟨False, fun R cm B Y => R.Splice cm Y ∧ ¬ PrunedLedger.Minted B Y⟩

/-- both at once -/
def both : Halt U := ⟨False, fun R cm B Y => splice.f R cm B Y ∧ (unrec P).f R cm B Y⟩

/-- a last step: number of the release (the name of its new os₁), root, input, hk and cw, os₂ -/
abbrev Rq (Q : ℕ) (St X Str Os : Type) := Fin Q × St × X × (Str × Str) × Os

/-- Registry and hosts.  in ∈ X holds τ, statement and input.  inner: all inner steps, on any coins ξ. -/
structure World (U Q : ℕ) (Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type) where
  T : Tau → Two St In D₁ D₂ Pt Rc Ob
  dec : X → Tau × St × In
  chk : Tau → Pair U → Bk → Prop          -- all blocks of the named chains pass Check
  stm : Form → ℕ → St                     -- id and root from form and anchor
  coins : Law Ξ
  inner : Tau → Ξ → Env U ℕ → Hon U ℕ → Fin Q → Pair U → Bk → X × (Str × Str) × Os
  Fn : Td → Tau
  base : Td → Law (Option (St → In))        -- Sim's inputs: base and trapdoor; none: making the base fails
  A : Tau → AdvB U Bk (List Rc × Option Ob)

variable {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob)
namespace World
def ok (τ : Tau) (q : Rq Q St X Str Os) : Prop :=
  ∃ i, w.dec q.2.2.1 = (τ, q.2.1, i) ∧ (w.T τ).Valid q.2.1 i
/-- Side s of the game; true iff it ends with v (none: a halt).  A pair that does not count, and release
number Q + 1, end the game with output false. -/
def byte (hl : Halt U) (s : Bool) (v : Option Bool) (τ : Tau) (ξ : Ξ) (E : Env U ℕ) :
    AdvB U Bk (List Rc × Option Ob) → Rec U → Hon U ℕ → Box → ℕ →
      Adv Unit Unit (Rq Q St X Str Os) (List Rc × Option Ob) Bool
  | .out b, _, _, _, _ => .done (decide (some b = v))
  | .wit x y D k, R, h, B, n => byte hl s v τ ξ E k R h (B.addV P E.H x y D) n
  | .move m o k, R, h, B, n =>
    let cm := cmOf E.H ([false, true].flatMap fun t => (R.names t m).filterMap (R.plain t))
    let r := PrunedLedger.moveR P S E h B (m.move s)
    if ¬ (w.chk τ m o ∧ Agree P R cm m) then .done (decide (some false = v))
    else if ∃ ch ∈ chains m, ∃ x ∈ PrunedLedger.forms ch, hl.f R cm B x.2 then .done (decide (none = v))
    else match r.1 with
      | .form Y an => if hn : n < Q then
          let q := (⟨n, hn⟩, w.stm Y an, w.inner τ ξ E h ⟨n, hn⟩ m o)
          if hl.v ∧ ¬ w.ok τ q then .done (decide (none = v))
          else .req q fun a => byte hl s v τ ξ E (k r.1 (some a)) (R.after m r.1) r.2.1 r.2.2 (n + 1)
        else .done (decide (some false = v))
      | _ => byte hl s v τ ξ E (k r.1 none) (R.after m r.1) r.2.1 r.2.2 n

/-- ℬ: runs 𝒜, Check and ℰ, and answers releases by a -/
def prog (τ : Tau) (a : Fin Q → St → List Rc × Option Ob) : AdvB U Bk (List Rc × Option Ob) → ℕ → Adv2 U
  | .out b, _ => .out b
  | .wit x y D k, n => .boxV x y D (prog τ a k n)
  | .move m o k, n => if w.chk τ m o then .move m fun r => match r with
      | .form Y an => if hn : n < Q then prog τ a (k r (some (a ⟨n, hn⟩ (w.stm Y an)))) (n + 1) else .out false
      | _ => prog τ a (k r none) n
    else .out false

variable (N : ℕ) [NeZero N] (H : Hash ℕ) {ν : Type} [Finite ν] (atom : ℕ → ν) (cap : ℕ)
/-- the game over attempts, for τ, seeds ρ (as in realFixed) and coins ξ -/
def tree (hl : Halt U) (s : Bool) (v : Option Bool) (ω : Tau × (ν → Fin N) × Ξ) :=
  steps (fun q => (w.T ω.1).res q.2.1) (List.finRange cap)
    (w.byte P S hl s v ω.1 ω.2.2 (PrunedLedger.envR S (KeyedHops.om H fun i => ω.2.1 (atom i))) (w.A ω.1)
      ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩ 0)
def draw (μ : Law Tau) : Law (Tau × (ν → Fin N) × Ξ) :=
  μ.bind fun τ => (unif (ν → Fin N)).bind fun ρ => w.coins.map fun ξ => (τ, ρ, ξ)
/-- the game as a Side: each release names a new hidden os₁ -/
def side (μ : Law Tau) (hl : Halt U) (s : Bool) (v : Option Bool) :
    Side (Tau × (ν → Fin N) × Ξ) Unit Unit (Rq Q St X Str Os × Fin cap) Rc (Fin Q) Str Os X cap :=
  ⟨w.draw N μ, w.tree P S N H atom cap hl s v, id, fun _ => 2, fun q => q.1.1, fun q => q.1.2.2.2.1,
    fun q => q.1.2.2.2.2, Prod.snd, fun q => q.1.2.2.1⟩
def att (x : X) := (w.T (w.dec x).1).att (w.dec x).2.1 (w.dec x).2.2

/-- Sim's draws: one set for each release and attempt -/
abbrev Tape (Q cap : ℕ) (D₁ D₂ : Type) := Fin Q × Fin cap → D₁ × D₂
def sim (τ : Tau) (base : St → In) (F : Tape Q cap D₁ D₂) (n : Fin Q) (st : St) (i : Fin cap) : Rc :=
  (w.T τ).att st (base st) (F (n, i)).1 (F (n, i)).2
variable [Finite Td] [Nonempty Td] [Finite St] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
/-- mean over ℬ's coins td, base, tape; 0 where making the base fails -/
def mean (f : Td → (St → In) → Tape Q cap D₁ D₂ → ℝ) : ℝ :=
  (unif Td).E fun td => (w.base td).E fun o => o.elim 0 fun base => (unif _).E (f td base)
/-- the chance that 𝒢₁ ends with v -/
def pr1 (hl : Halt U) (s : Bool) (v : Option Bool) : ℝ := w.mean cap fun td base F =>
  (w.draw N (ret (w.Fn td))).Pr fun ω => (w.tree P S N H atom cap hl s v ω).eval id
    (fun q => w.sim cap (w.Fn td) base F q.1.1 q.1.2.1 q.2) = true
/-- ℬ on its coins -/
def B (td : Td) (base : St → In) (F : Tape Q cap D₁ D₂) : Adv2 U :=
  w.prog (w.Fn td) (fun n st => stepD ((w.T (w.Fn td)).res st) (w.sim cap (w.Fn td) base F n st) (List.finRange cap))
    (w.A (w.Fn td)) 0
end World
end NodeHiding
