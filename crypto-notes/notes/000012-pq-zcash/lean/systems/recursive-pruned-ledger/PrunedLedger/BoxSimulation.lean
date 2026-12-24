import PrunedLedger.NodeSimulation
import PrunedLedger.StepBox
/-! Definitions for the simulation with a box of steps, kept by Sim; and what Leak's messages are made of -/
namespace PrunedLedger.Guard
open Hide Split
/-- a box: an input x reads H on calls b x; the box also hears each reply -/
structure Mach (β ι : Type) where (calls : β → ι → List Call) (put : Hash Nat → β → ι → β) (hear : β → Reply → β)
/-- the box of steps: steps, tokens, roots of releases -/
def stepBox (P : Rows) (T : M.Table) (S' : Scheme Nat) (dc : Nat) : Mach M.Bx (M.Row × M.Put × List Call) :=
  ⟨fun b x => x.2.2 ++ b.L, fun H b x => (b.list x.2.2).put P T S' dc H x.1 x.2.1,
    fun b r => match r with | .form Y an => { b with rel := (0, Y, an) :: b.rel } | .words os => { b with ots := os ++ b.ots } | _ => b⟩
inductive AdvAnyBox (U : Nat) (β ι : Type) | out (b : Bool) | ask (c : Call) (k : Nat → AdvAnyBox U β ι)
  | put (x : ι) (k : β → AdvAnyBox U β ι) | move (m : Move U) (k : Reply → AdvAnyBox U β ι)
variable (P : Rows) (S : Setup) {U : Nat} {α β ι : Type} (X : Mach β ι)
/-- the real game; of B only the cc words are read -/
def gameBox (E : Env U Nat) : AdvAnyBox U β ι → Hon U Nat → Box → β → Bool
  | .out v, _, _, _ => v | .ask c k, h, B, b => gameBox E (k (c.val E.H)) h B b
  | .put x k, h, B, b => let b := X.put (M.on E.H (X.calls b x)) b x; gameBox E (k b) h B b
  | .move m k, h, B, b => let r := moveR P S E h B m; gameBox E (k r.1) r.2.1 r.2.2 (X.hear b r.1)
/-- Leak has rs, h, s; Sim has g, B, b -/
def worldBox (rs : List Nat) : AdvAnyBox U β ι → Hon U T → LS → Table Tag → Box → β → O Tag
  | .out v, _, _, _, _, _ => .ret v
  | .ask c k, h, s, g, B, b => LeakSimulator.H g (.call c.1 c.2) fun v => worldBox rs (k v) h s g B b
  | .put x k, h, s, g, B, b => answers g (X.calls b x) fun vs =>
      let b := X.put (tableH (X.calls b x) vs) b x; worldBox rs (k b) h s g B b
  | .move m k, h, s, g, B, b => (leak (moveL P (envT S rs) B.m h m) s).run g [] fun o g l =>
      let r := Split.build P S B l o.1.1; worldBox rs (k r.1) o.1.2 o.2 g r.2 (X.hear b r.1)
def simulatedBox (A : AdvAnyBox U β ι) (b : β) : O Tag := (leak (seeds S) ⟨[], 0⟩).run (fun _ => none) [] fun o g _ =>
  worldBox P S X o.1 A ⟨[], [], []⟩ o.2 g ⟨[], [], []⟩ b
def asking : List Call → (List Nat → Adv U) → Adv U
  | [], k => k [] | c :: D, k => .ask c fun v => asking D fun vs => k (v :: vs)
/-- the same adversary with the box inside; Q and Z are read from it -/
def inside : AdvAnyBox U β ι → β → Adv U
  | .out v, _ => .out v | .ask c k, b => .ask c fun v => inside (k v) b
  | .put x k, b => asking (X.calls b x) fun vs => let b := X.put (tableH (X.calls b x) vs) b x; inside (k b) b
  | .move m k, b => .move m fun r => inside (k r) (X.hear b r)

mutual
/-- the words written in a term are in W -/
def Lit (W : Nat → Prop) : T → Prop | .w n => W n | .atom _ => True | .h _ a => Lits W a
def Lits (W : Nat → Prop) : List T → Prop | [] => True | x :: a => Lit W x ∧ Lits W a
end
def Written (W : Nat → Prop) : Pm α → Prop
  | .ret _ => True | .shw x k => Lit W x ∧ Written W k | .dec x k => Lit W x ∧ ∀ v, Written W (k v)
  | .test x y k => Lit W x ∧ Lit W y ∧ ∀ r, Written W (k r)
def Holds (W : Nat → Prop) (s : LS) : Prop := ∀ e ∈ s.tab, ∀ v, .w v ∈ e.2 :: e.1.args → W v
/-- Recipes exist: each old word, point and peek is made of words in W, which grows only by
draws and by answers of H on such words. -/
def Said : LK (α × LS) → (Nat → Prop) → Prop
  | .ret a, W => Holds W a.2
  | .say .new k, W | .coin k, W => ∀ v, Said (k v) fun u => u = v ∨ W u
  | .say (.old v) k, W => W v ∧ Said (k v) W
  | .say (.opens p v) k, W => (∀ u ∈ v :: p.args, W u) ∧ Said (k v) W
  | .peek p k, W => (∀ u ∈ p.args, W u) ∧ ∀ v, Said (k v) fun u => u = v ∨ W u
end PrunedLedger.Guard
