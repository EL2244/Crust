import Vrf.Symmetric.Statement.AsconSecret
import Vrf.Symmetric.Statement.QuantumSecrecy
import Vrf.Vole.AesHide.Statement.Padded
import Vrf.Qrom.Statement.Checked
/-! # The VRF of the crate against quantum queries

The salt of a proof and the output are hashes of the value, and the coins are a hash of the offset. So δ is bounded by a game
of prediction on Ascon's permutation. The reduction measures before each layer whether a query names an unopened value, and
loses the factor 4 d + 1 under a root. There is one user. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Quantum.Puncture Quantum.Textbook

section Spy
variable {Q G σ β α : Type} {R : Q → Type} {RG : G → Type} {S : Regs}
  (h : (x : Q) → σ → Prog G RG (R x × σ)) (guess : σ → Q → Option β) (check : β → Prog G RG Bool)
def guessed (s : σ) : Prog Q R S.V → Option β | .ask c _ => guess s c | _ => none
/-- The run under the host h. Before each layer it checks the guess that each query stands for, measures whether one is right, and
clears the bits. At a find it measures the queries and lists their guesses. -/
def watching : Tree S Q R α → σ → Tree (flagged S) G RG (List β)
  | .ret _, _ => .ret []
  | .draw p k, s => .draw p fun b => watching (k b) s
  | .ask c k, s => after ((guess s c).elim (pure false) check) fun b =>
      if b then .ret (guess s c).toList else after (h c s) fun r => watching (k r.1) r.2
  | .act m op k, s => .act m (fun o => Unrolled.widen unflag (op o)) fun o => watching (k o) s
  | .layer l f k, s =>
    let flag (x : S.X) : Prog G RG (flagged S).V := (fun b => (0, if b then 1 else 0)) <$> (guessed guess s (f x)).elim (pure false) check
    .layer l flag <| .act 2 (test (fun z => (unflag z).2 ≠ 0) fun _ => False) fun o => .layer l flag <| match o with
      | 0 => .layer l (fun x => (fun r => (r.1, 0)) <$> (f x).serve h s) (watching k s)
      | 1 => .act _ (fun o => Unrolled.widen unflag (measure S o)) fun o => .ret <|
          (Finset.univ.filter fun z => (Fintype.equivFin S.Basis z).castSucc = o).toList.head?.elim [] fun z =>
            l.toList.filterMap fun u => guessed guess s (f (z.1 u))
      | 2 => .ret []
end Spy

namespace AsconVrf
open Keys (Key)
variable (In : Type) (u : Setting)
abbrev Oracle := Hash In ⊕ Z (params In u)
abbrev Oracles : Oracle In u → Type := Two (Ans expand In) (V (params In u))
abbrev frameOf := aesFrame In (params In u)
/-- A test (x, δ) or a padded check (x, group, f, y); and a check of a value. -/
abbrev Peeks := ((In × Blk) ⊕ In × Padded.Group (params In u) × (Key → Blk) × Blk) ⊕ In × Block
/-- **The owner in the game of prediction** also holds uniform pads for each input. A test passes for the offset, and a padded
check for pad + f k = y. Both give the key and the pads of x. All peeks may be made in superposition. -/
@[reducible] def probed [Fintype In] : System (Oracle In u) (Oracles In u) :=
  let C := (frameOf In u).keyed
  { C.values with
    σ := Key × (In → Padded.Pads (params In u))
    start := do let y ← C.keygen; let a ← sample (unif _); pure (y.1, y.2, a)
    output := fun pk x k => some <$> C.value pk k.1 x, act := fun _ a => a.elim
    Peek := Peeks In u, Seen := Two (fun _ => Option (Key × Padded.Pads (params In u))) fun _ => Bool
    peek := fun pk => fun
      | .inl (.inl g), k => pure (if offset k.1 = g.2 then some (k.1, k.2 g.1) else none)
      | .inl (.inr g), k => pure (if k.2 g.1 g.2.1 + g.2.2.1 k.1 = g.2.2.2 then some (k.1, k.2 g.1) else none)
      | .inr g, k => (decide <| · = g.2) <$> C.value pk k.1 g.1 }
/-- The values with their proofs, and the outputs H′(pk, x, y). -/
abbrev values := ((frameOf In u).core (aesSystem (params In u) Stmt.name 0)).system
  (((frameOf In u).core (aesSystem (params In u) Stmt.name 0)).lasting 1 false true)
def valued : Normal.Valued (values In u) := Normal.scheme.valued _ _ fun _ _ _ _ => trivial
abbrev outputs := (crate In u).system ((crate In u).lasting 1 false true)
abbrev Point := (PK × In) × Block
abbrev Foe := Attacker (outputs In u).Pub ((Oracle In u ⊕ Point In) ⊕ (outputs In u).Ask)
  (Two (Two (Oracles In u) fun _ => Dg) (outputs In u).Reply) Prop
/-- The simulator, which runs the owner and sets H′ at opened values. -/
def honestly : (outputs In u).Sim := Normal.toScheme (Normal.honest (valued In u) Dg id Normal.named)

/-! ## The reduction -/
variable {In u}
/-- Its inner calls: oracles, the opening of an input, which gives the statement and its proof, and a check of a value. -/
abbrev Inner (In : Type) (u : Setting) : Oracle In u ⊕ In ⊕ In × Block → Type :=
  Two (Oracles In u) (Two (fun _ => St In × Option (Proof (ops (params In u)))) fun _ => Bool)
/-- Its tables: salts, H′, and the outputs. -/
abbrev Own (In : Type) := (St In → Dg) × (Point In ⊕ Fin 1 × In → Dg)
variable (pk : PK) (t : Own In)
/-- The attacker's calls, after the statements L were opened. A salt is read from the oracle at the whole statement, once it is open. -/
def front : (c : (Oracle In u ⊕ Point In) ⊕ (outputs In u).Ask) → List (St In) →
    Prog _ (Inner In u) (Two (Two (Oracles In u) fun _ => Dg) (outputs In u).Reply c × List (St In))
  | .inl (.inl (.inr (.inl (.salt a)))), L => (·, L) <$> (L.find? fun s => decide (s.name = a)).elim (pure (t.1 a)) fun s =>
      call (R := Inner In u) (.inl (.inr (.inl (.salt s))))
  | .inl (.inl c), L => (·, L) <$> call (R := Inner In u) (.inl c)
  | .inl (.inr z), L => pure (t.2 (if ∃ s ∈ L, ((s.pk, s.x), s.y) = z then .inr (0, z.1.2) else .inl z), L)
  | .inr (.output e), L => pure (some (t.2 (.inr e)), L)
  | .inr (.act (.prove _ x _)), L => (fun r => ((r.2.map fun π => (r.1.y, dress π), ()), r.1 :: L)) <$> call (R := Inner In u) (.inr (.inl x))
  | .inr (.act (.corrupt _)), L => pure (none, L)
  | .inr (.peek p), _ => p.elim
/-- The guess at an unopened value that a call for a salt or for H′ makes. -/
def guess (L : List (St In)) : (Oracle In u ⊕ Point In) ⊕ (outputs In u).Ask → Option (In × Block)
  | .inl (.inl (.inr (.inl (.salt a)))) => if a.name = a ∧ a.pk = pk ∧ ∀ s ∈ L, s.x ≠ a.x then some (a.x, a.y) else none
  | .inl (.inr z) => if z.1.1 = pk ∧ ∀ s ∈ L, s.x ≠ z.1.2 then some (z.1.2, z.2) else none
  | _ => none
/-- The attacker, watched. -/
def watched (A : Foe In u) : Prog _ (Inner In u) (List (In × Block)) :=
  (watching (front t) (guess pk) (fun g => call (R := Inner In u) (.inr (.inr g))) (A.tree fun _ => pk) []).shadow
    (Unrolled.beside unflag 0 A.start)
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
abbrev Above (In : Type) [Fintype In] (u : Setting) := Prog _ (Two (Oracles In u) (probed In u).Reply)
def ask (c : (probed In u).Ask) : Above In u ((probed In u).Reply c) := right (call c)
/-- The simulator's calls. A trial that passes gives the key, and so the witness. -/
def trials : (c : Padded.Call (params In u) (Hash In)) → Above In u (Padded.Reply (params In u) (Ans expand In) c) :=
  let give (s : St In) (r : Option (Key × Padded.Pads (params In u))) := r.bind fun y => if Valid s y.1 then some (witness s y.1, y.2) else none
  fun | .inl (.inl c) => left (call c) | .inl (.inr _) => pure true
      | .inr (.inl g) => give g.1 <$> ask (.peek (.inl (.inl (g.1.x, g.2))))
      | .inr (.inr g) => give g.1 <$> ask (.peek (.inl (.inr (g.1.x, g.2.1, fun k => g.2.2.1 (witness g.1 k), g.2.2.2))))
/-- The inner calls, answered by the simulator and the owner, where d was read at the start. -/
def back (d : (frameOf In u).D) : (c : Oracle In u ⊕ In ⊕ In × Block) → Shelf (params In u) → Above In u (Inner In u c × Shelf (params In u))
  | .inl (.inl g), l => (·, l) <$> left (call (R := Oracles In u) (.inl g))
  | .inl (.inr z), l => (Padded.host ν (.hash z) l).via trials
  | .inr (.inl x), l => do
    let y ← ask (.output x); let s ← left (left ((frameOf In u).claim pk d x (y.getD 0)))
    (fun r => ((s, r.1), r.2)) <$> (Padded.host ν (.prove s ()) l).via trials
  | .inr (.inr g), l => (·, l) <$> ask (.peek (.inr g))
/-- **The predictor.** -/
def predictor (A : Foe In u) : (probed In u).Player (List (In × Block)) := fun pk => do
  let d ← left ((frameOf In u).read pk); let t ← sample (unif (Own In))
  Prod.fst <$> (watched pk t A).serve (back pk ν d) []

/-- A claim on each attacker with q oracle calls in d layers, h classical ones and n requests. -/
def EachFoe (C : ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (_ν : ℕ), Foe In u →
    (_q _d _h _n : ℕ) → Prop) : Prop :=
  ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ) (A : Foe In u) (q d h n : ℕ),
    u.Crate → u.Wired → 0 < ν → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) → C In u ν A q d h n
/-- **The VRF of the crate.** The key's 640 calls of AES-256 count twice, and the offsets 0 and 1 cost 2^-127. After 2^64 proofs the error of
hiding is about 2^-35, so the bound is void for d above 2^33 (Statement/CrateIdeal.lean has the range). -/
def CrateQuantum : Prop := EachFoe fun In _ u _ _ ν A q d h n =>
  (honestly In u).Still (fun _ => unif Dg) 3 ∧ (honestly In u).delta (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.shadow ≤
    √((4 * d + 1) * ((probed In u).chance (aesWorld In u) ((probed In u).predicts (q + 1)) (predictor ν A) +
      quantumErr (params In u) ν n (work q d (h + 1280 + n * npHide (params In u) : ℕ)))) + 2 / 2 ^ 128
/-- The predictor is a circuit with 3 q slots in 3 d layers. A slot makes at most 2^(ν + 1) - 2 peeks and 2^ν calls of the
proof's oracles, and one hash of a key or an input or one check of a value. It asks for n values. -/
def PredictorLifts : Prop := EachFoe fun In _ u _ _ ν A q d h n => ∀ pk, let h' := h + n * (2 * nvHide (params In u))
  Qrom.Counted (probed In u).mark tests (2 ^ (ν + 1) - 2) (3 * q) (3 * d) ((2 ^ (ν + 1) - 2) * (h + h')) (predictor ν A pk) ∧
  Qrom.Counted (probed In u).mark onZ (2 ^ ν) q d (640 + 2 ^ ν * h') (predictor ν A pk) ∧
  Law.Calls asks (predictor ν A pk) n ∧
  Qrom.Counted (probed In u).mark (· matches .inl (.inl _) | .inr (.output _) | .inr (.peek (.inr _))) 1 (3 * q) (3 * d) (2 * h + 2 * n + 3)
    (predictor ν A pk)
end AsconVrf
end Vrf.Symmetric
