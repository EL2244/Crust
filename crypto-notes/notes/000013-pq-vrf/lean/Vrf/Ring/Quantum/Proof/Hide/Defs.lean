import Vrf.Ring.Quantum.Statement.Simulator
import Vrf.Ring.Quantum.Proof.Hide.Chain
import Vrf.Vole.Proof.Quantum.WholePaths
import Vrf.Vole.Proof.Quantum.Slot
/-! # The prover and the simulator as requests on a finite table of blocks -/
noncomputable section
namespace Vrf.Ring.Hide
open Classical Common Common.Subgaussian Vrf.Ascon Vrf.Vole Vrf.Nizk Vrf.Qrom Vrf.Late Function Gadget Shape Setup
variable {S : Setup} {ℓ : S.Lanes} {X M : Type}

/-! ## Blocks -/
/-- One fixed message. -/
def base (m : M) : M := @Classical.arbitrary M ⟨m⟩
/-- Finitely many blocks: nodes of the tree, salts of the fixed message, and all that read no statement. -/
def near : S.Hash ℓ X M → Prop
  | .rest ⟨.node _ p _, _⟩ => p ∈ S.tree.1.nodes ++ S.tree.2.nodes
  | .outer (.inl b) _ => b.2.1 = base b.2.1
  | .rest ⟨.first (some _) .., _⟩ | .rest ⟨.coins .., _⟩ | .rest ⟨.keyed .., _⟩ | .rest ⟨.salt .., _⟩ => False
  | _ => True
/-- The block that serves the salts of all messages. -/
def saltAt (b : X × M × Block × S.z.Sent) (d : Fin 1 → S.z.D) : {b : S.Hash ℓ X M // near b} :=
  ⟨.outer (.inl (b.1, base b.2.1, b.2.2)) d, rfl⟩
def salted : S.Hash ℓ X M → Prop | .outer (.inl _) _ => True | _ => False
variable (ℓ X M) in
abbrev Spot := {b : S.Hash ℓ X M // near b}
abbrev Spot.Ans (b : Spot ℓ X M) : Type := b.1.Read
variable (ℓ X M) in
abbrev Slate := Table (Spot.Ans (ℓ := ℓ) (X := X) (M := M))
def Spot.law (b : Spot ℓ X M) : PMF b.Ans := unif _
/-- The points that a cipher may answer. -/
def ciphered : S.Hash ℓ X M → Prop
  | .rest ⟨.node .., _⟩ | .rest ⟨.leaf .., _⟩ | .rest ⟨.one _, _⟩ | .rest ⟨.chi _, _⟩ => True | _ => False
variable (ℓ X M) in
/-- The answers of `Setup.coded` from a table of blocks. -/
structure Model where
  tab : Slate ℓ X M → Table (S.digests ℓ X M).Ans
  /-- A salt is the value at its block, moved by a permutation. -/
  mix : X × M × Block × S.z.Sent → (Fin 1 → S.z.D) → S.z.Salt ≃ S.z.Salt
  salt : ∀ T b d, tab T (.outer (.inl b) d) = mix b d (T (saltAt b d))
  plain : ∀ T y (h : near y.home), ¬ ciphered y → ¬ salted y → tab T y = y.read (T ⟨y.home, h⟩)
  own : ∀ T T' y, ciphered y → (∀ h, T ⟨y, h⟩ = T' ⟨y, h⟩) → tab T y = tab T' y
variable (S X M) in
abbrev Pts := Table (Pt.Ans : S.Point X M → Type)
/-- The answers of `Setup.scheme`. -/
def Model.pts (μ : Model ℓ X M) (T : Slate ℓ X M) : Pts S X M := fun z => val (μ.tab T) ((S.digests ℓ X M).run z)

/-! ## Prefixes: the fresh salt, the salt and three digests -/
variable (S) in
abbrev Pre : ℕ → Type | 0 => S.z.Sent | 1 => S.z.Salt | _ + 2 => S.z.D
def kind : S.Hash ℓ X M → Option (Σ i, Pre S i)
  | .outer (.inl b) _ => some ⟨0, b.2.2.2⟩
  | .inner (.inr a) => some ⟨1, a.2.1⟩
  | .outer (.inr b) _ => some ⟨1, b.1⟩
  | .rest ⟨.node σ .., _⟩ | .rest ⟨.leaf σ .., _⟩ | .rest ⟨.label σ .., _⟩ | .rest ⟨.first _ σ .., _⟩ => some ⟨1, σ⟩
  | .rest ⟨.one h, _⟩ | .rest ⟨.second h .., _⟩ => some ⟨2, h⟩
  | .rest ⟨.chi h, _⟩ | .rest ⟨.third h .., _⟩ => some ⟨3, h⟩
  | .rest ⟨.grind h _, _⟩ => some ⟨4, h⟩
  | _ => none
variable (ℓ X M) in
def kinds : Kinds (Spot ℓ X M) where
  D := Pre S
  fin | 0 | 1 | _ + 2 => inferInstance
  ne | 0 | 1 | _ + 2 => inferInstance
  pre i b := (kind b.1).bind fun a => if h : a.1 = i then some (h ▸ a.2) else none
  apart i j b := by
    rcases kind b.1 with _ | a
    · exact fun h => (h rfl).elim
    · exact fun h h' => (by_contra fun n => h (dif_neg n) : a.1 = i).symm.trans (by_contra fun n => h' (dif_neg n))

/-! ## Requests -/
variable (S X M)
abbrev O := (S.whole X M).ops
abbrev Sh := (S.whole X M).S
/-- A statement with a witness. -/
abbrev Req := {p : S.St X M × KeyBits × Fin S.N // (S.outer X M).rel p.1 p.2}
abbrev Reply := Proof (O S X M) × ℕ
variable {S X M}
def Req.msg (s : Req S X M) : (S.whole X M).R.St × (S.whole X M).R.Say := (s.1.1, (), fun _ _ => ())
def Req.str (s : Req S X M) : Vole.Bits (Sh S X M).Wit := string s.1.1 s.1.2
variable (S X M) in
/-- The messages of a proof, from coins in C, the salt, the table and the challenges. -/
structure Talk (C : Type) where
  sent : C → S.z.Sent
  fst : Req S X M → C → S.z.Salt → Pts S X M → (Sh S X M).First
  snd : Req S X M → C → S.z.Salt → Pts S X M → Rel.Mat (S := Sh S X M) (S.whole X M).R → (Fin 4 → S.G.K) × (Fin 4 → S.G.K)
  thd : Req S X M → C → S.z.Salt → Pts S X M → ((S.whole X M).R.NH → S.G.K) → (Fin 8 → S.G.K) × S.G.K
namespace Talk
variable {C : Type} (t : Talk S X M C) (s : Req S X M) (x : C) (g : Pts S X M)
def σ : S.z.Salt := g (.salt s.1.1 (t.sent x))
def h₁ : S.z.D := g (.first none (t.σ s x g) (t.fst s x (t.σ s x g) g) ())
def h₂ : S.z.D := let a := t.snd s x (t.σ s x g) g (g (.one (t.h₁ s x g))).1; g (.second (t.h₁ s x g) a.1 a.2 ())
def h₃ : S.z.D := let a := t.thd s x (t.σ s x g) g (g (.chi (t.h₂ s x g))); g (.third (t.h₂ s x g) a.1 a.2)
def ys : (i : ℕ) → Pre S i | 0 => t.sent x | 1 => t.σ s x g | 2 => t.h₁ s x g | 3 => t.h₂ s x g | _ + 4 => t.h₃ s x g
end Talk

/-! ## The prover -/
variable (S X M) in
abbrev Coins := S.z.Sent × (S.Seed × S.Seed) × ((Sh S X M).Mask → Vole.Bits S.G.Spare)
def prover : Talk S X M (Coins S X M) where
  sent x := x.1
  fst s x σ g := (val g ((O S X M).commit s.str σ x.2)).1
  snd s x σ g A := let a := val g ((O S X M).commit s.str σ x.2); let R := (S.whole X M).R
    (R.lines (S := Sh S X M) A a.2.2.1 fun k => along (R.quad s.1.1 () k) a.2.2.1.1 a.2.2.2.1 1,
      R.lines (S := Sh S X M) A a.2.2.2 fun k => along (R.quad s.1.1 () k) a.2.2.1.1 a.2.2.2.1 2)
  thd s x σ g χ := let a := val g ((O S X M).commit s.str σ x.2)
    let A := Rel.coeffA (Rel.batch (S := Sh S X M) (S.whole X M).R s.1.1 () [((), ())] χ) a.2.2.1 a.2.2.2; (fun k => A (k + 1), A 0)
/-- The proof with its bits of work. -/
def proved (s : Req S X M) (x : Coins S X M) (g : Pts S X M) : Option (Reply S X M) :=
  let σ := prover.σ s x g; let a := val g ((O S X M).draft s.msg s.str x.1 σ x.2)
  (val g ((O S X M).search a.1 ((O S X M).T.reveal σ x.2.1 (s.str ∘ .inl)) (List.finRange _))).map fun y => (a.2 y, (g (.grind a.1 y.1)).val)
def realRun (μ : Model ℓ X M) : (kinds ℓ X M).Run Spot.Ans (Req S X M) (Coins S X M) (Reply S X M) Unit :=
  ⟨fun _ => unif _, fun s x T => prover.ys s x (μ.pts T), fun s x T => ⟨proved s x (μ.pts T), none, fun _ => none, False⟩⟩

/-! ## The simulator -/
variable (S) in
abbrev Plan := Fin S.z.counters → Fin S.z.den × S.G.Chal
variable (S X M) in
/-- The fresh salt, the plan, the opening, the draws and the left-over coins. -/
abbrev Draw := S.z.Sent × Plan S × List S.Seed × (Sh S X M).Draws × (Sh S X M).Left
def found (X M : Type) (P : Plan S) : Option (Fin S.z.counters × S.G.Chal) := (S.whole X M).faker.found P
/-- The challenge of the plan, or zero. -/
def chal (X M : Type) (P : Plan S) : S.G.Chal := (found X M P).elim 0 (·.2)
def opening (X M : Type) (c : S.G.Chal) : PMF (List S.Seed) := (S.whole X M).faker.opening c
def draws (T : Shape) : PMF T.Draws := unif _
def lefts (T : Shape) : PMF T.Left := unif _
def drawn : PMF (Draw S X M) := (unif _).bind fun r => (unif _).bind fun P => (opening X M (chal X M P)).bind fun o =>
  (draws _).bind fun d => (lefts _).map fun left => (r, P, o, d, left)
def seeds (g : Pts S X M) (σ : S.z.Salt) (c : S.G.Chal) (o : List S.Seed) : S.G.Leaves S.Seed :=
  (val g ((O S X M).T.regrow σ c o)).getD default
def seen (s : Req S X M) (x : Draw S X M) (σ : S.z.Salt) (g : Pts S X M) : (O S X M).Seen :=
  val g ((O S X M).look s.msg σ (chal X M x.2.1) (seeds g σ (chal X M x.2.1) x.2.2.1) x.2.2.2.1)
def faker : Talk S X M (Draw S X M) where
  sent x := x.1
  fst s x σ g := (fun i j => ((seen s x σ g).t i j).1, x.2.2.2.1.1, x.2.2.2.1.2.1)
  snd s x σ g A := let α := x.2.2.2.1.2.2.2.1
    (α, Rel.beta (S := Sh S X M) (S.whole X M).R s.1.1 () A α (seen s x σ g).q (S.G.lift (chal X M x.2.1)))
  thd s x σ g χ := let a := x.2.2.2.1.2.2.2.2.1
    (a, Rel.const (Rel.batch (S := Sh S X M) (S.whole X M).R s.1.1 () [((), ())] χ) a (seen s x σ g).q (S.G.lift (chal X M x.2.1)))
/-- The page with the counter i. -/
def pageAt (s : Req S X M) (x : Draw S X M) (g : Pts S X M) (i : Fin S.z.counters) : S.Page X M := let σ := faker.σ s x g
  ⟨s.msg, x.1, σ, x.2.1, i, chal X M x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, seen s x σ g⟩
def page (s : Req S X M) (x : Draw S X M) (g : Pts S X M) : Option (S.Page X M) := (found X M x.2.1).map fun y => pageAt s x g y.1
/-- What a page answers, for the witness w, over the table T. -/
def shadow (m : S.Page X M) (w : KeyBits × Fin S.N) (T : Slate ℓ X M) : Over (Spot.Ans (ℓ := ℓ) (X := X) (M := M)) := fun b =>
  (m.sets b.1).or ((m.guess b.1).map fun δ => (m.tell δ w b.1).getD (T b))
def shown (m : S.Page X M) : Reply S X M := (m.proof, (m.plan m.i).1.val)
def simRun (μ : Model ℓ X M) : (kinds ℓ X M).Run Spot.Ans (Req S X M) (Draw S X M) (Reply S X M) Unit :=
  ⟨fun _ => drawn, fun s x T => faker.ys s x (μ.pts T), fun s x T => let m := page s x (μ.pts T)
    ⟨m.map shown, none, m.elim (fun _ => none) (shadow · s.1.2 T), m = none⟩⟩
variable [Fintype (Spot ℓ X M)]
/-- Each request on a table of its own. -/
def freshReal (μ : Model ℓ X M) := (realRun μ).new Spot.law 5
def freshSim (μ : Model ℓ X M) := (simRun μ).new Spot.law 5
end Vrf.Ring.Hide
