import Vrf.Vole.Statement.Quantum
import Vrf.Symmetric.Keys.Statement.Calls
/-! # Adaptive soundness where the leaves come from an ideal primitive

The primitive, such as an ideal cipher, is a draw u of μ that fixes the table t u. Its calls count. The lucky sets may read u. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Symmetric.Keys Fintype
open Quantum (Tabled)
variable {U Z Z' G Y α : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type} (P : PublicCoin (Two V' V) α Y)
  (μ : PMF U) (t : U → Table V') (ν : (z : Z) → PMF (V z))

def PublicCoin.cheatsIdeal (E : Env G RG) (p : Prog ((Z' ⊕ Z) ⊕ G) (Two (Two V' V) RG) α) : ℝ :=
  Vole.cheats (Core.beside (Core.beside (Core.table μ t) (.random ν)) E) p (fun x => Core.left (P.verify x)) P.untrue
def PublicCoin.ForcesIdeal (E : U → Table V → Y → Prop) : Prop := ∀ u g x, Fits ν g →
  val (tabs t id (u, g)) (P.verify x) = true → P.untrue x → E u g (P.view (tabs t id (u, g)) x)
/-- An accepted untrue output names one of m commitments that is ambiguous, or has a lucky last call. -/
def RunningIdeal : Prop := ∀ (U Z Z' G K Cm α Y : Type) (V : Z → Type) (V' : Z' → Type) (RG : G → Type) [∀ z, Fintype (V z)]
  μ (t : U → Table V') ν (E : Env G RG) a (P : PublicCoin (Two V' V) α Y) (cell : Z → K) (lucky : U → Table V → K → Prop)
  [∀ k, Fintype {z // cell z = k}] o (amb : U → Cm → Prop) (named : Y → Finset Cm) (names : Y → Finset K) p (q d h n r r₀ m : ℕ) (ε ε₀ : ℝ),
  let C u : Select.Chain V K (J := 0) fun _ => Unit := ⟨cell, nofun, nofun, nofun, nofun, fun g _ => lucky u g⟩
  let o' := Sum.elim Qrom.all (o ∘ cell)
  0 ≤ ε → 0 ≤ ε₀ → Tabled E a → (∀ u, (C u).Ok ν o ε) → (∀ Ω τ, Even (Ω := Ω) μ t τ (fun u _ => amb u) r₀ ε₀) →
  (∀ y, (named y).card ≤ m) → (∀ y, (names y).card ≤ r) → Player a o' q d h p → P.Ok o' n →
  P.ForcesIdeal t ν (fun u g y => (∃ c ∈ named y, amb u c) ∨ ∃ k ∈ names y, lucky u g k) →
  P.cheatsIdeal μ t ν E p ≤ Core.work q d (h + n + r + r₀ * m) * max ε ε₀
/-- The same with digests. The choice of the lucky challenge may read the finitely many points that k marks. -/
def ChainedIdeal : Prop := ∀ (U Z Z' G K Cm α Y : Type) (V : Z → Type) (V' : Z' → Type) (RG : G → Type) [∀ z, Fintype (V z)]
  μ (t : U → Table V') ν (E : Env G RG) a (P : PublicCoin (Two V' V) α Y) (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)]
  [∀ i, Nonempty (D i)] (C : U → Select.Chain V K D) [∀ u k, Fintype ((C u).Cell k)] o o₁ (k : Z → Bool) (amb : U → Cm → Prop)
  (named : Y → Finset Cm) (script : U → Table V → Y → (Fin J → Z) × K) p (q d h n r₀ m : ℕ) (ε ε₀ M : ℝ), let o' := Sum.elim Qrom.all o₁
  0 ≤ ε → 0 ≤ ε₀ → 0 < M → (∀ i, M ≤ card (D i)) → Tabled E a → (∀ u, (C u).Ok ν o ε ∧ o ∘ (C u).cell = o₁) →
  {z | k z}.Finite → (∀ z, k z → ¬ o₁ z) → (∀ u g g' y, (∀ z, k z → g' z = g z) → script u g' y = script u g y) →
  (∀ Ω τ, Even (Ω := Ω) μ t τ (fun u _ => amb u) r₀ ε₀) → (∀ y, (named y).card ≤ m) → Player a o' q d h p → P.Ok o' n →
  P.ForcesIdeal t ν (fun u g y => (∃ c ∈ named y, amb u c) ∨ (C u).Hit g (script u g y).1 (script u g y).2) →
  P.cheatsIdeal μ t ν E p ≤ Core.work q d (h + n + r₀ * m) * ε₀ +
    (if ∀ u, (C u).Apart then chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J

/-! ## Trees from the primitive, with hashed labels and challenges -/
section
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Salt F : Type} (f : (z : Z) → Prog Z' V' (V z))
/-- The same trees and challenges, with each call answered by f. -/
@[reducible] def Trees.via (T : Trees S V Salt) : Trees S V' Salt :=
  { T with grow := fun σ a δ => (T.grow σ a δ).via f, reveal := fun σ a δ c => (T.reveal σ a δ c).via f,
           regrow := fun σ c o => (T.regrow σ c o).via f }
@[reducible] def Chain.via (C : Chain R V Salt F) : Chain R V' Salt F :=
  ⟨C.D, C.counters, fun s σ x m => (C.first s σ x m).via f, fun h => (C.one h).via f, fun h α β m => (C.second h α β m).via f,
    fun k h => (C.ask k h).via f, fun k h m => (C.next k h m).via f, fun h => (C.chi h).via f, fun h a b => (C.third h a b).via f,
    fun h i => (C.last h i).via f⟩
variable {X : Space (S := S)} [∀ z, Nonempty (V' z)] (T : Trees S V' X.Salt) (e : X.Tops ≃ T.Tops)
  (leaf : X.Salt → (i : Fin S.τ) → Idx (S.n i) → S.Seed → Prog Z' V' (S.Tape i))
/-- The trees and leaves call the primitive, and all else is as in the hashed form. -/
def ciphered (C : X.Chain R) (sa : Salting R.St X.Sent X.Salt) (co : Coins X.Key X.Sent) : Ops R (Z' ⊕ Pt R X) (Two V' Pt.Ans) :=
  let O := hashed (T.via fun _ => pure (Classical.arbitrary _)) e C sa co
  { Salt := X.Salt, Sent := X.Sent, T := T.via fun z => call (R := Two V' Pt.Ans) (.inl z),
    C := C.via fun z => call (R := Two V' Pt.Ans) (.inr z), nonce := Core.right O.nonce, salt := fun s r => Core.right (O.salt s r),
    coins := fun s σ w => Core.right (O.coins s σ w), leaf := fun σ i j s => Core.left (leaf σ i j s),
    hash := fun σ c x l => Core.right (O.hash σ c x l) }
end
/-- **Leaves from an ideal cipher**, as in Symmetric.Keys.RowA, on any trees that the cipher grows. A commitment is the pair of blocks
that the key with the seed gives at z and z', and at most r positions share a block. The verifier draws nothing and makes n calls. -/
def CipherLeaves : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes) (N NO Tops A κ B : Type) [Fintype NO] [Nonempty NO]
  [Fintype Tops] [Nonempty Tops] [Fintype κ] [Fintype B] [Nonempty B] (T : Trees S (fun _ : κ × Bool × B => B) z.Salt) (e : Tops ≃ T.Tops)
  leaf sa co (ε : ℝ) (D : R.Doom ε) (key : A × S.Seed ↪ κ) (part : z.Salt × (Σ i, Idx (S.n i)) → A) (b b' : z.Salt × (Σ i, Idx (S.n i)) → B)
  (cut : S.Com ↪ B × B) (r n : ℕ), Function.Injective S.lift → R.Graded (S.dm + 1) → card S.Seed ≤ card B →
  card (z.Salt × (Σ i, Idx (S.n i))) ≤ card B ^ 2 → (∀ x, b x ≠ b' x) → 1 ≤ r → (∀ a y, {x | part x = a ∧ (b x = y ∨ b' x = y)}.ncard ≤ r) →
  (∀ E σ i j s, let x := (σ, ⟨i, j⟩); cut (val (cipher E) (leaf σ i j s)).1 = (E (key (part x, s)) (b x), E (key (part x, s)) (b' x))) →
  let O C := ciphered (X := z.space S N NO Tops) T e leaf C sa co
  let E₀ := Core.beside (Core.idealCipher κ B) (.random (Pt.law (R := R) (X := z.space S N NO Tops)))
  let W (q d h : ℕ) := Core.work q d (h + n + nv S R)
  (∀ C s π, C = digests R _ ∨ (∃ c, C = running R _ c) → NoDraw ((O C).verify s π) ∧ Law.Calls Qrom.all ((O C).verify s π) n) →
  (∀ c, (O (running R _ c)).QSound E₀ D fun q d h => W q d h * max (roundErr S z (card S.Chal) ε) (r / card B)) ∧
  ∀ M : ℝ, 0 < M → (z.binds ∨ sa.Room M) → M ≤ card z.D → (O (digests R _)).QSound E₀ D fun q d h =>
    W q d h * (r / card B) + chainBound (W q d h) (roundErr S z (card S.Chal) ε) M (R.more + 4)
end Vrf.Vole
