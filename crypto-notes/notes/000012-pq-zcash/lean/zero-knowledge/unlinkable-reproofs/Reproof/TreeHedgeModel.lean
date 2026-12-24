import Reproof.Model
/-! Tree generator, hedged draws.  Definitions only. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

/-- A forest on the leaves of one round.  Nd i: nodes of height i; children are indexed by
Option B, so the arity is ν = |B| + 1; L = V* holds labels; leaf values are fixed inside leaf. -/
structure Forest (Nd : ℕ → Type) (B L V Z : Type) [AddCommGroup L] where
  i₀ : ℕ
  kid : ∀ i, Nd (i + 1) × Option B → Nd i
  par : ∀ i, Nd i → Nd (i + 1) × Option B
  par_kid : ∀ i < i₀, ∀ x, par i (kid i x) = x
  kid_par : ∀ i < i₀, ∀ n, kid i (par i n) = n
  leaf : Nd 0 → V → Z
  node : ∀ i, Nd (i + 1) → (Option B → Z) → Z
  root : (Nd i₀ → Z) → Z
  cut : L → V                              -- salt from a label (the first e entries)
  pool : ∀ i, Law (Nd i → L)
  key : ℕ → Law (L →+ (B → L))             -- key i serves height i + 1

/-- keys of heights 1..i and pools of heights 0..i-1 -/
def Seed (Nd : ℕ → Type) (B L : Type) [AddCommGroup L] : ℕ → Type
  | 0 => Unit
  | i + 1 => ((L →+ (B → L)) × (B → L) × (Nd i → L)) × Seed Nd B L i

/-- any q of the values are independent and uniform -/
def Wise {α L : Type} [Finite L] [Nonempty L] (q : ℕ) (μ : Law (α → L)) : Prop :=
  ∀ S : Finset α, S.card ≤ q → μ.map (fun f (a : S) => f a) = unif (S → L)

namespace Forest
variable {Nd : ℕ → Type} {B L V Z : Type} [AddCommGroup L] (G : Forest Nd B L V Z)

/-- digests from salts -/
def dg (s : Nd 0 → V) : ∀ i, Nd i → Z
  | 0, n => G.leaf n (s n)
  | i + 1, n => G.node i n fun b => dg s i (G.kid i (n, b))

def Path (J : Finset (Nd 0)) : ∀ i, Nd i → Prop
  | 0, n => n ∈ J
  | i + 1, n => ∃ b, Path J i (G.kid i (n, b))

def Side (J : Finset (Nd 0)) (i : ℕ) (n : Nd i) : Prop :=
  ¬ G.Path J i n ∧ (i = G.i₀ ∨ (i < G.i₀ ∧ G.Path J (i + 1) (G.par i n).1))

/-- shown data: the salts of J and the digests of side nodes -/
def shown (J : Finset (Nd 0)) (s : Nd 0 → V) : (Nd 0 → Option V) × ∀ i, Nd i → Option Z :=
  (fun n => if n ∈ J then some (s n) else none,
   fun i n => if G.Side J i n then some (G.dg s i n) else none)

/-- (root, shown data) when the opened set is the function Jf of the root -/
def seen (Jf : Z → Finset (Nd 0)) (s : Nd 0 → V) :=
  let d := G.root (G.dg s G.i₀); (d, G.shown (Jf d) s)

/-- (s, k + T s) -/
def split (T : L →+ (B → L)) (k : B → L) (s : L) : Option B → L := fun o => o.elim s (k + T s)

/-- leaf labels from the labels at height i -/
def expand : ∀ i, Seed Nd B L i → (Nd i → L) → Nd 0 → L
  | 0, _, lab => lab
  | i + 1, σ, lab => expand i σ.2 fun n =>
      split σ.1.1 σ.1.2.1 (lab (G.par i n).1) (G.par i n).2 + σ.1.2.2 n

variable [Finite B] [Finite L]
def seed : ∀ i, Law (Seed Nd B L i)
  | 0 => ret ()
  | i + 1 => (G.key i).bind fun T => (unif (B → L)).bind fun k => (G.pool i).bind fun pl =>
      (seed i).map fun σ => ((T, k, pl), σ)

/-- the salts made by the generator -/
def gen : Law (Nd 0 → V) := do
  let top ← G.pool G.i₀
  let σ ← G.seed G.i₀
  pure fun n => G.cut (G.expand G.i₀ σ top n)

/-- the hypotheses on the generator, for at most t opened leaves -/
structure OK [Finite V] [Nonempty V] (t : ℕ) : Prop where
  cut : (unif L).map G.cut = unif V
  key : ∀ i < G.i₀, Universal (G.key i)
  pool : ∀ i ≤ G.i₀, Wise ((Nat.card B + 1) * t) (G.pool i)
  top : Nat.card (Nd G.i₀) ≤ (Nat.card B + 1) * t
end Forest

/-- node digests from leaf digests -/
def Forest.up {Nd : ℕ → Type} {B L V Z : Type} [AddCommGroup L] (G : Forest Nd B L V Z)
    (d : Nd 0 → Z) : ∀ i, Nd i → Z
  | 0, n => d n
  | i + 1, n => G.node i n fun b => G.up d i (G.kid i (n, b))

/-- The compiler on a tree: one sealed round, challenges read only the root, Out
reads the root, the opened salts and the side digests, at most t leaves are opened. -/
structure OnTree {X W Ω Msg C A P B L V Z : Type} {Nd : ℕ → Type} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup L] [Fintype (Nd 0)] (I : IOP X W Ω Msg C (Nd 0) A)
    (K : Compiler X Msg C (Nd 0) A V Z P) (G : Forest Nd B L V Z) (t : ℕ) : Prop where
  one : 0 < I.n ∧ ∀ j, I.rnd j = 0
  few : ∀ x m c, (univ.filter (I.opened x m c)).card ≤ t
  H : ∃ H' : _ → _ → _ → _ → Z → C, ∀ x T k m d so,
    K.H x T k m (fun j => some (d j)) so = H' x T k m (G.root (G.up d G.i₀))
  Out : ∃ Out' : _ → _ → _ → _ → Z → _ → (∀ i, Nd i → Option Z) → Option P, ∀ x T k d v so,
    K.Out x (T, k, fun j => some (d j), some (v, so)) = Out' x T k v (G.root (G.up d G.i₀)) so
      fun i n => if G.Side (univ.filter (I.opened x v.1 v.2.tail)) i n then some (G.up d i n) else none

/-- Prove with only the result shown, from the law of one attempt's result -/
def first {P : Type} (att : Law (Option P)) (cap : ℕ) : Law (Option P) :=
  (retry att id cap).map Prod.snd

/-- hedged draws: τ₁ + F(2, in, τ₀ + F(1, in, τ₁)) -/
def saltDraw {In T₀ T₁ : Type} [Add T₀] [Add T₁] (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (i : In)
    (τ : T₀ × T₁) : T₁ := τ.2 + F₂ (i, τ.1 + F₁ (i, τ.2))

/-- the game in which attempt q reads (in, τ) = pr b q and returns the record rc in draws -/
def saltedGame {In T₀ T₁ Req Ans : Type} [Add T₀] [Add T₁] (Adv : Adversary Req Ans)
    (pr : Bool → Req → In × T₀ × T₁) (rc : In → T₁ → Ans) (n : ℕ) (b : Bool)
    (F : (In × T₁ → T₀) × (In × T₀ → T₁)) : Law Bool :=
  Adv.play (fun q => ret (rc (pr b q).1 (saltDraw F.1 F.2 (pr b q).1 (pr b q).2))) n []

/-- equal (in, τ) for b = 0 exactly when for b = 1; at most Q attempts with each number -/
def TapeRule {In T Req : Type} {R : ℕ} (pr : Bool → Req → In × T) (num : In → Fin R) (Q : ℕ)
    (l : List Req) : Prop :=
  (∀ q ∈ l, ∀ q' ∈ l, pr false q = pr false q' ↔ pr true q = pr true q') ∧
  ∀ b i, (l.filter fun q => num (pr b q).1 = i).length ≤ Q
end Reproofs
