import Vrf.Vole.Statement.Explain
import Vrf.Vole.Statement.Direct
import Vrf.Vole.Proof.Val
import Vrf.Vole.Proof.EndingSearch
/-! # The terms of the proof of Theorem 3

A veil is what the proof uses of a tree. A job is a simulated proof with its witness and left-over seeds. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape
open scoped ENNReal

/-- The program calls only points in A. -/
def Only {Z α : Type} {V : Z → Type} (A : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only A (k b)
  | .ask z k => A z ∧ ∀ v, Only A (k v)
/-- T with the entries of H written over it. -/
def atop {Z : Type} {V : Z → Type} (T H : Tab V) : Tab V := fun z => (H z).or (T z)

variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
/-- The tapes that the verifier computes. -/
def Ops.opened {Z : Type} {V : Z → Type} (O : Ops R Z V) (σ : O.Salt) (c : S.Chal) (s : S.Leaves S.Seed)
    (hidden : Fin S.τ → S.Com) : Prog Z V S.Tapes := (fun t i j => t ⟨i, j⟩) <$> allD fun y : Σ i, Idx (S.n i) =>
  if y.2 = part c y.1 then pure (hidden y.1, 0, 0) else O.leaf σ y.1 y.2 (s y.1 y.2)

variable {X : Space (S := S)} (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (short : S.Chal → Prop)
  (opening : S.Chal → PMF T.Open)
structure Veil where
  (Rest : Type) [fin : Fintype Rest] [ne : Nonempty Rest]
  top : Bits S.Head → S.Chal → T.Open → Rest → T.Tops
  nodes : X.Salt → Bits S.Head → S.Chal → T.Open → Rest → Tab (Pt.Ans (R := R) (X := X))
  seed : Bits S.Head → S.Chal → T.Open → Rest → Fin S.τ → S.Seed
  onPath : S.Chal → X.N → Prop
  nodes_at : ∀ σ δ c o u z, nodes σ δ c o u z ≠ none → ∃ p s, z = .node σ p s ∧ onPath c p
  few : ∀ σ δ c o u, (Tab.dom (nodes σ δ c o u)).encard ≤ (∑ i, 2 ^ (S.n i + 1) : ℕ)
  law : ∀ σ δ c, short c → ((unif T.Tops).bind fun a => (lawWith (ro Pt.law) (T.reveal σ a δ c) fun _ => none).map (a, ·)) =
    (opening c).bind fun o => (unif Rest).map fun u => (top δ c o u, some o, nodes σ δ c o u)
  long : ∀ σ δ c a g, ¬ short c → val g (T.reveal σ a δ c) = none
  opens : ∀ σ δ c u g, short c → ∀ o ∈ (opening c).support, Extends g (nodes σ δ c o u) →
    let s' := val g (T.grow σ (top δ c o u) δ)
    val g (T.reveal σ (top δ c o u) δ c) = some o ∧ (∃ s ∈ val g (T.regrow σ c o), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = seed δ c o u i ∧ ∑ j, S.head (s' i j) = δ
  regrows : ∀ σ c, short c → ∀ o ∈ (opening c).support, Leaves (·.isSome) (T.regrow σ c o)
  regrow_only : ∀ σ c o, Only (fun z => ∃ p s, z = .node σ p s ∧ ¬ onPath c p) (T.regrow σ c o)
  grow_only : ∀ σ a δ, Only (fun z => ∃ p s, z = .node σ p s) (T.grow σ a δ)
  plain : ∀ σ a δ c o, NoDraw (T.grow σ a δ) ∧ NoDraw (T.reveal σ a δ c) ∧ NoDraw (T.regrow σ c o)
attribute [instance] Veil.fin Veil.ne

variable {T short opening} (Y : Veil T short opening)
namespace Veil
/-- The hidden points in the trees. -/
def inTree (σ : X.Salt) (w : Bits S.Wit) (c : S.Chal) (o : T.Open) (u : Y.Rest) (z : Pt R X) : Prop :=
  Y.nodes σ (w ∘ .inl) c o u z ≠ none ∨ ∃ i, z = .leaf σ i (part c i) (Y.seed (w ∘ .inl) c o u i)
/-- On fresh oracles, each point is among the nodes, leaves and labels of a proof with chance ε at most. -/
def Spread (ε : ℝ≥0∞) : Prop := ∀ e sa co σ w c z, short c → let O := hashed T e (digests R X) sa co
  mean (opening c) (fun o => mean (unif Y.Rest) fun u => mean (unif S.Draws) fun d =>
    mean (lawWith (ro Pt.law) (T.regrow σ c o >>= fun s => (s.getD default, ·) <$> O.opened σ c (s.getD default) d.2.2.1)
      fun _ => none) fun r => let l := label (corrected (rows r.1.1 r.1.2 c) d.1 c)
      ind (r.2 z ≠ none ∨ Y.inTree σ w c o u z ∨ ∃ t k, z = .label σ t k (l k) ∨ z = .label σ t k (l k + S.cut w))) ≤ ε
/-- Each hidden point in the trees is read as a guess at the cut witness, or is met by a share ε of the left-over seeds. -/
def Guards (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label)) (ε : ℝ≥0∞) : Prop := ∀ σ w c o z,
  (path σ o c z).length ≤ 1 ∧ ((path σ o c z).length = 1 → ∃ s, (∃ p, z = .node σ p s) ∨ ∃ i j, z = .leaf σ i j s) ∧
  mean (unif Y.Rest) (fun u => ind (Y.inTree σ w c o u z ∧ S.cut w ∉ path σ o c z)) ≤ ε
end Veil

/-- The challenges that the verifier takes leave the checks polynomials in Δ. -/
class Ending.Fine (ζ : Ending X) : Prop where wide : Function.Injective S.lift → ∀ c, ζ.takes c → S.Wide c
instance : (Ending.plain : Ending X).Fine := ⟨fun inj _ => .of_ne inj⟩
theorem Ending.Ok.fine {ζ : Ending X} (h : ζ.Ok R) : ζ.Fine := ⟨ζ.wide h⟩
/-- All choices of a hashed form with digests, for the ending ζ. -/
structure Setup (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (ζ : Ending X := .plain) where
  (T : Trees S (Pt.Ans (R := R) (X := X)) X.Salt) (e : X.Tops ≃ T.Tops) (sa : Salting R.St X.Sent X.Salt)
  (co : Coins X.Key X.Sent) (short : S.Chal → Prop) (opening : S.Chal → PMF T.Open)
  (path : X.Salt → T.Open → S.Chal → Pt R X → List (Bits S.Label)) (Y : Veil T short opening)
  (St W K : Type) (U : Outer R St W K) (x : St → W → Bits S.Wit) (a : St → R.Say) (t : ℕ)
namespace Setup
variable {ζ : Ending X} (A : Setup R X ζ)
abbrev O := hashed A.T A.e (ζ.chain R) A.sa A.co
abbrev F : Faker A.O := ζ.faker A.short A.opening A.path
abbrev Γ : Nizk.System A.U.rel (Pt.Ans (R := R) (X := X)) (Proof A.O) A.K := { A.O.system A.F A.U A.co.once A.t with
  prove s w := do let y ← sample (A.U.wit s w); ζ.prove A.O (A.U.st s, y.2) y.1
  verify s π := if A.U.fits s π.later.m1 then ζ.verify A.O (A.U.st s) π else pure false }
theorem Γ_eq : A.Γ = ζ.system A.O A.F A.U A.co.once A.t := rfl
theorem found_eq (p) : A.F.found p =
    ((List.finRange _).find? fun i => decide (ζ.Valid A.short (p i))).map fun i => (i, ζ.chal (p i)) := ζ.found_eq ..
abbrev Sim := List (A.St × Option (A.O.Made A.F))
/-- The left-over coins of n proofs. -/
abbrev Ω (n : ℕ) := Fin n → A.Y.Rest × S.Left
structure Job where (s : A.St) (w : A.W) (m : A.O.Made A.F) (k : ℕ)
variable {A}
def Ω.at {n : ℕ} (ω : A.Ω n) (k : ℕ) : A.Y.Rest × S.Left := if h : k < n then ω ⟨k, h⟩ else Classical.arbitrary _
/-- The requests that reached the simulator's draws. -/
def firsts : List (A.St × A.W) → List (A.St × A.W)
  | [] => []
  | x :: L => if A.co.once ∧ ∃ y ∈ L, A.U.st y.1 = A.U.st x.1 then firsts L else x :: firsts L
def jobs : List (A.St × A.W) → A.Sim → List A.Job
  | x :: L, y :: l => (y.2.map fun m => ⟨x.1, x.2, m, l.length⟩).toList ++ jobs L l
  | _, _ => []
/-- The point of the coins, where they are derived. -/
def coinsAt (s : A.St) (w : A.W) (σ : X.Salt) : Pt R X := .coins (if X.binds then some (A.U.st s) else none) σ (S.cut (A.x s w))
/-- The hidden points of a job, under any tag. -/
def Job.hid (j : A.Job) (u : A.Y.Rest) (z : Pt R X) : Prop :=
  (A.co.once ∧ z = coinsAt j.s j.w j.m.σ) ∨ A.Y.inTree j.m.σ (A.x j.s j.w) j.m.π.later.c j.m.π.opening u z ∨
    ∃ t k, z = .label j.m.σ t k (j.m.note k + S.cut (A.x j.s j.w))
def Job.ground (j : A.Job) (z : Pt R X) : Prop := ∃ i, z = .grind j.m.h i ∨ z = .delta j.m.h i
/-- The event after which the games may differ. -/
def bad {n : ℕ} (L : List (A.St × A.W)) (l : A.Sim) (log : Nizk.Log (Pt.Ans (R := R) (X := X))) (ω : A.Ω n) : Prop :=
  (∃ y ∈ l, y.2 = none) ∨ (∃ j ∈ jobs (firsts L) l, ∃ z ∈ log, j.ground z.1 ∨ j.hid (ω.at j.k).1 z.1) ∨
    ¬ (jobs (firsts L) l).Pairwise fun j j' => j.m.h ≠ j'.m.h ∧ ∀ z, ¬ (j.hid (ω.at j.k).1 z ∧ j'.hid (ω.at j'.k).1 z)
end Setup
end Vrf.Vole
