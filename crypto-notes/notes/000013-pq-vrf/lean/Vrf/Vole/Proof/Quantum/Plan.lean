import Vrf.Vole.Statement.EndingsQuantumHide
import Vrf.Vole.Proof.EndingSearch
import Vrf.Math.Late.Statement
/-! # What the quantum proofs need of trees and of chains -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Fintype Qrom Late
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

abbrev Tab (X : Space (S := S)) (R : Rel S.K S.Wit S.Pad) := Table (Pt.Ans (R := R) (X := X))
abbrev Ov (X : Space (S := S)) (R : Rel S.K S.Wit S.Pad) := Over (Pt.Ans (R := R) (X := X))
/-- The program draws nothing, and its value depends on the points that I marks alone. -/
def Within {Z α : Type} {V : Z → Type} (I : Z → Prop) (p : Prog Z V α) : Prop :=
  NoDraw p ∧ ∀ g g', (∀ z, I z → g z = g' z) → val g p = val g' p
def Pt.isNode (σ : X.Salt) : Pt R X → Prop | .node σ' .. => σ' = σ | _ => False
def Pt.isTree (σ : X.Salt) : Pt R X → Prop | .node σ' .. | .leaf σ' .. => σ' = σ | _ => False
/-- Points for digests and for the challenges before the last. -/
def Pt.isChain : Pt R X → Prop | .first .. | .second .. | .next .. | .third .. | .one _ | .ask .. | .chi _ => True | _ => False
/-- The entries at the hidden leaves. -/
def leafOv (σ : X.Salt) (c : S.Chal) (seed : Fin S.τ → S.Seed) (t : (i : Fin S.τ) → S.Tape i) : Ov X R
  | .leaf σ' i j s => if σ' = σ ∧ j = part c i ∧ s = seed i then some (t i) else none
  | _ => none
def Ov.or (A B : Ov X R) : Ov X R := fun z => (A z).or (B z)
variable {T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt} {e C sa co}
/-- What the simulator answers at the points that it guesses, for the witness w. -/
def told {Z : Type} {V : Z → Type} {O : Ops R Z V} {F : Faker O} (A : O.Tells F) (m : O.Kept F) (w : Bits S.Wit) : Over V :=
  fun z => (A.guess m z).bind fun δ => if S.cut w = δ then A.tell m w z else none
/-- The commitments of the leaves with the seeds s. -/
def comsOf (g : Tab X R) (σ : X.Salt) (s : S.Leaves S.Seed) : S.Leaves S.Com := fun i j => (g (.leaf σ i j (s i j))).1

/-- The chain calls its own points, and the last challenge is that of the ending ζ at d h. -/
structure ChainOk (C : X.Chain R) (d : C.D → X.D) (n : C.counters = X.counters) (I : X.Salt → C.D → Prop) (J : X.Salt → Pt R X → Prop)
    (ζ : Ending X := .plain) : Prop where
  sub : ∀ σ z, J σ z → z.isChain
  first : ∀ s σ f m, Within (J σ) (C.first s σ f m) ∧ ∀ g, I σ (val g (C.first s σ f m))
  one : ∀ σ h, I σ h → Within (J σ) (C.one h)
  second : ∀ σ h α β m, I σ h → Within (J σ) (C.second h α β m) ∧ ∀ g, I σ (val g (C.second h α β m))
  ask : ∀ σ k h, I σ h → Within (J σ) (C.ask k h)
  next : ∀ σ k h m, I σ h → Within (J σ) (C.next k h m) ∧ ∀ g, I σ (val g (C.next k h m))
  chi : ∀ σ h, I σ h → Within (J σ) (C.chi h)
  third : ∀ σ h a b, I σ h → Within (J σ) (C.third h a b) ∧ ∀ g, I σ (val g (C.third h a b))
  last : ∀ h i, C.last h i = (ζ.chain R).last (d h) (i.cast n)
/-- The first valid counter of a plan, for any chain. -/
def Ending.foundAt (ζ : Ending X) {m : ℕ} (n : m = X.counters) (short : S.Chal → Prop)
    (old : (Fin X.counters → Fin X.den × S.Chal) → Option (Fin m × S.Chal)) (p : Fin X.counters → Fin X.den × S.Chal) :
    Option (Fin m × S.Chal) := match ζ with
  | .plain | .two => old p
  | _ => ((List.finRange _).find? fun i => decide (ζ.Valid short (p i))).map fun i => (i.cast n.symm, ζ.chal (p i))
/-- The simulator of the ending on any chain. -/
abbrev Ending.fakerOn (ζ : Ending X) {C : X.Chain R} {sa co} (d : C.D → X.D) (n : C.counters = X.counters) (short : S.Chal → Prop) (opening : S.Chal → PMF T.Open)
    (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label)) : Faker (hashed T e C sa co) :=
  { hashedFaker (T := T) (e := e) (sa := sa) (co := co) d n short opening path with
    found := ζ.foundAt n short (hashedFaker (T := T) (e := e) (sa := sa) (co := co) d n short opening path).found }
theorem Ending.foundAt_eq (ζ : Ending X) {C : X.Chain R} {sa co} (d : C.D → X.D) (n short opening path p) :
    (ζ.fakerOn (T := T) (e := e) (sa := sa) (co := co) d n short opening path).found p =
    ((List.finRange _).find? fun i => decide (ζ.Valid short (p i))).map fun i => (i.cast n.symm, ζ.chal (p i)) := by
  cases ζ
  iterate 2 exact congrArg (Option.map _) (congrArg (List.find? · _) (funext fun i => decide_eq_decide.2 .rfl))
  all_goals rfl

/-- The hidden paths of the trees, drawn with no witness. y is shown with the proof, and u never. -/
structure Paths (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) where
  (Y U : Type) (shown : S.Chal → PMF Y) (rest : PMF U) (short : S.Chal → Prop) (opening : S.Chal → PMF T.Open)
  (base : S.Chal → Y → U → T.Tops) (shift : Bits S.Head → S.Chal → T.Tops ≃ T.Tops) (opens : Bits S.Head → S.Chal → Y → T.Open)
  (nodes : X.Salt → S.Chal → Y → U → Ov X R) (seed : S.Chal → Y → U → Fin S.τ → S.Seed)
namespace Paths
variable (H : Paths T)
def hid (σ : X.Salt) (c : S.Chal) (y : H.Y) (u : H.U) (t : (i : Fin S.τ) → S.Tape i) : Ov X R :=
  (H.nodes σ c y u).or (leafOv σ c (H.seed c y u) t)
structure Ok [Fintype (Pt R X)] (ε : ℝ) : Prop where
  grow : ∀ σ a δ, Within (Pt.isNode σ) (T.grow σ a δ)
  reveal : ∀ σ a δ c, Within (Pt.isNode σ) (T.reveal σ a δ c)
  regrow : ∀ σ c o, Within (Pt.isNode σ) (T.regrow σ c o)
  own : ∀ σ c y u z, ¬ z.isNode σ → H.nodes σ c y u z = none
  long : ∀ c, ¬ H.short c → ∀ g σ a δ, val g (T.reveal σ a δ c) = none
  opening : ∀ δ c, (H.shown c).map (H.opens δ c) = H.opening c
  law : ∀ σ c, H.short c → ((H.shown c).bind fun y => H.rest.bind fun u => (pi Pt.law).map fun g =>
    (H.base c y u, fill (H.nodes σ c y u) g)) = (unif T.Tops).bind fun a => (pi Pt.law).map (a, ·)
  /-- The verifier reads no hidden node. -/
  unread : ∀ σ δ c, ∀ y ∈ (H.shown c).support, ∀ u g, H.short c →
    val (fill (H.nodes σ c y u) g) (T.regrow σ c (H.opens δ c y)) = val g (T.regrow σ c (H.opens δ c y))
  opened : ∀ σ δ c, ∀ y ∈ (H.shown c).support, ∀ u g, H.short c → (∀ z v, H.nodes σ c y u z = some v → g z = v) →
    let a := H.shift δ c (H.base c y u); let s' := val g (T.grow σ a δ)
    val g (T.reveal σ a δ c) = some (H.opens δ c y) ∧
    (∃ s ∈ val g (T.regrow σ c (H.opens δ c y)), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
    (∀ i, s' i (part c i) = H.seed c y u i) ∧ ∀ i, S.lead i → ∑ j, S.head (s' i j) = δ
  before : ∀ σ c z, H.short c → mean (H.shown c) (fun y => mean H.rest fun u => ind (∃ t, H.hid σ c y u t z ≠ none)) ≤ .ofReal ε
/-- After the proof is shown, the simulator answers hidden nodes and leaves, or they stay hidden. It guesses nothing else. -/
structure After (F : Faker (hashed T e C sa co)) (A : (hashed T e C sa co).Tells F) (ε : ℝ) : Prop where
  own : ∀ m z, ¬ z.isTree m.σ → A.guess m z = none
  after : ∀ m w, ∀ y ∈ (H.shown m.c).support, m.o = H.opens (w ∘ .inl) m.c y → H.short m.c → ∀ (g : Tab X R) z,
    mean H.rest (fun u => ind ((H.hid m.σ m.c y u (m.unseen w).1 z).getD (g z) ≠ (told A m w z).getD (g z))) ≤ .ofReal ε
/-- A label of the verifier is hard to guess: its hash covers the commitments, or it is spread over the openings. -/
def Labels (ε : ℝ) : Prop := Function.Injective X.tag ∨ ∀ σ δ c (g : Tab X R) k l, H.short c →
  mean (H.shown c) (fun y => ind (∃ s ∈ val g (T.regrow σ c (H.opens δ c y)), ∃ t fix, label (corrected (rows s t c) fix c) k = l)) ≤ .ofReal ε
end Paths
/-- A part of the commitments that does not depend on the witness has the chance η at most, but for tables of chance β. -/
structure Marks (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) [Fintype (Pt R X)] (η β : ℝ) where
  (M : Type) (mark : S.Leaves S.Com → M) (key : X.Salt → T.Tops → Tab X R → M) (good : Tab X R → Prop)
  eq : ∀ σ a δ g, mark (comsOf g σ (val g (T.grow σ a δ))) = key σ a g
  near : ∀ σ a g g', (∀ z, z.isTree σ → g z = g' z) → key σ a g = key σ a g'
  spread : ∀ g σ k, good g → mean (unif T.Tops) (fun a => ind (key σ a g = k)) ≤ .ofReal η
  rare : mean (pi Pt.law) (fun g => ind (¬ good g)) ≤ .ofReal β

/-! ## The two forms -/
abbrev LeanForm.trees (F : LeanForm) : Trees F.S (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.z.Salt := F.ops.T
abbrev Whole.trees (F : Whole) : Trees F.S (Pt.Ans (S := F.S) (R := F.R) (X := F.X)) F.z.Salt := F.ops.T
def LeanPaths : Prop := ∀ (F : LeanForm) [Fintype (Pt (S := F.S) F.R F.X)], F.G.Exact → F.co.Underived → let ε : ℝ := 1 / 2 ^ card F.Head
  ∃ H : Paths F.trees, H.short = (fun _ => True) ∧ (H.opening = fun _ => unif (F.G.Pos → Bits F.Head)) ∧ H.Ok ε ∧ H.Labels ε ∧
    ∀ C K, H.After K (F.tells C K) ε
def WholePaths : Prop := ∀ (F : Whole) [Fintype (Pt (S := F.S) F.R F.X)], let ε : ℝ := 1 / card F.Seed
  ∃ H : Paths F.trees, H.short = (Whole.size · ≤ F.cap) ∧ (H.opening = fun c => (unif (Fin (Whole.size c) → F.Seed)).map List.ofFn) ∧
    H.Ok ε ∧ ∀ C (K : Faker (wholeOps F.G F.z F.tree F.cap C F.sa F.co)), H.After K ⟨fun _ _ => none, fun _ _ _ => none⟩ ε
def LeanMarks : Prop := ∀ (F : LeanForm) [Fintype (Pt (S := F.S) F.R F.X)] (B : ℕ), 2 ^ card F.Head ≤ card F.Com →
  Nonempty (Marks F.trees (F.spread B) (F.fibre B))
def WholeMarks : Prop := ∀ (F : Whole) [Fintype (Pt (S := F.S) F.R F.X)], Nonempty (Marks F.trees (16 / card F.Seed ^ 2) F.classes)
end Vrf.Vole
