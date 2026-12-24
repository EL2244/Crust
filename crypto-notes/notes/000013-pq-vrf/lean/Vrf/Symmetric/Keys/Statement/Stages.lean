import Vrf.Qrom.Statement.Plant
import Vrf.Core.Statement.Scheme
import Vrf.Core.Statement.Problems
import Vrf.Math.Bits
import Vrf.Math.Ascon.Statement
/-! # Keys in two stages

The self-binding key of the Ascon VRF (designs/d-symmetric/proofs.md, Theorem A,
section 9). Owners are bounded in their queries alone, which may be quantum. -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Matrix
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {U Ω Z Z' K : Type} {V : Z → Type} {V' : Z' → Type}

/-- Two different keys pass. -/
def Twice (S : K → Prop) : Prop := ∃ k k', k ≠ k' ∧ S k ∧ S k'
/-- Two independent draws, and the oracles that read them. -/
def pair (μ : PMF U) (τ : PMF Ω) : PMF (U × Ω) := μ.bind fun u => τ.map (u, ·)
def tabs (t : U → Table V) (tab : Ω → Table V') (u : U × Ω) : Table (Two V V') := fun | .inl z => t u.1 z | .inr z => tab u.2 z
/-- A cipher, called in both directions as in `Core.idealCipher`. -/
def cipher {κ X : Type} (E : κ → Equiv.Perm X) : Table fun _ : κ × Bool × X => X := fun x => both (E x.1) x.2

/-- The public key of `k` is `(s, p₁, p₂)`. The seed `s` gives a point and a first map, and `(s, p₁)` gives a second map. -/
structure Stages where
  (S K C A₁ A₂ P₁ P₂ : Type) (one : C → A₁ → K → P₁) (two : C → A₂ → K → P₂) [fin : Fintype C] [ne : Nonempty C]
attribute [instance] Stages.fin Stages.ne
/-- The hashes give strings, which programs on the side oracles expand into the two maps. -/
structure Expand (T : Stages) (V' : Z' → Type) where
  (D₁ D₂ : Type) (x₁ : D₁ → Prog Z' V' T.A₁) (x₂ : D₂ → Prog Z' V' T.A₂)
  [fin₁ : Fintype D₁] [ne₁ : Nonempty D₁] [fin₂ : Fintype D₂] [ne₂ : Nonempty D₂]
attribute [instance] Expand.fin₁ Expand.ne₁ Expand.fin₂ Expand.ne₂
namespace Stages
variable (T : Stages)
abbrev PK := T.S × T.P₁ × T.P₂
def Opens (u : T.C × T.A₁ × T.A₂) (pk : T.PK) (k : T.K) : Prop := T.one u.1 u.2.1 k = pk.2.1 ∧ T.two u.1 u.2.2 k = pk.2.2
/-- Three independent hashes. -/
inductive Pt | point (s : T.S) | first (s : T.S) | second (s : T.S) (p : T.P₁)
/-- The hashes give the maps themselves. -/
@[reducible] def direct [Fintype T.A₁] [Nonempty T.A₁] [Fintype T.A₂] [Nonempty T.A₂] (V' : Z' → Type) : Expand T V' :=
  ⟨T.A₁, T.A₂, pure, pure⟩
end Stages
namespace Expand
variable {T : Stages} (X : Expand T V') {G : Type} (RG : G → Type)
abbrev Ans : T.Pt → Type | .point _ => T.C | .first _ => X.D₁ | .second .. => X.D₂
/-- The key's hashes, any further random oracles `G`, and the side oracles. -/
abbrev Run := Prog ((T.Pt ⊕ G) ⊕ Z') (Two (Two X.Ans RG) V')
def hash (z : T.Pt) : X.Run RG (X.Ans z) := call (R := Two (Two X.Ans RG) V') (.inl (.inl z))
def law (ρ : (x : G) → PMF (RG x)) : (z : T.Pt ⊕ G) → PMF (Two X.Ans RG z)
  | .inl (.point _) => unif T.C | .inl (.first _) => unif X.D₁ | .inl (.second ..) => unif X.D₂ | .inr x => ρ x
/-- The public key. -/
def commit (s : T.S) (k : T.K) : X.Run RG T.PK := do
  let c ← X.hash RG (.point s); let a₁ ← X.hash RG (.first s) >>= fun d => right (X.x₁ d)
  let a₂ ← X.hash RG (.second s (T.one c a₁ k)) >>= fun d => right (X.x₂ d)
  pure (s, T.one c a₁ k, T.two c a₂ k)
/-- What a verifier reads for a public key. -/
def read (pk : T.PK) : X.Run RG (T.C × T.A₁ × T.A₂) := do
  let c ← X.hash RG (.point pk.1); let d₁ ← X.hash RG (.first pk.1); let d₂ ← X.hash RG (.second pk.1 pk.2.1)
  pure (c, ← right (X.x₁ d₁), ← right (X.x₂ d₂))
/-- The public key has two openings, known or not. -/
def twice (pk : T.PK) : X.Run RG Prop := (fun u => Twice (T.Opens u pk)) <$> X.read RG pk
/-- The calls for the two maps count. -/
def counts : T.Pt ⊕ G → Bool | .inl (.point _) => false | .inl _ => true | .inr _ => false
/-- An owner names `m` public keys, and one has two openings with chance at most `W ε`. The side oracles read a draw of `τ`,
and `W` includes the verifier's two calls for each key. A classical owner has `W = h + 2 m`. -/
def Binds (τ : PMF Ω) (tab : Ω → Table V') (ε : ℝ) : Prop :=
  ∀ (G : Type) (RG : G → Type) (ρ : (x : G) → PMF (RG x)) (p : X.Run RG (List T.PK)) (m j q d h : ℕ),
    Counted all (Sum.elim counts fun _ => false) j q d h p →
    (beside (.random (X.law RG ρ)) (table τ tab)).Pr (p >>= fun l => anyOf (l.take m) (X.twice RG)) ≤
      work (j * q) d (h + 2 * m : ℕ) * ε
end Expand
/-- With maps straight from the hashes, beside any side oracles. -/
def Stages.Binds (T : Stages) [Fintype T.A₁] [Nonempty T.A₁] [Fintype T.A₂] [Nonempty T.A₂] (ε : ℝ) : Prop :=
  ∀ (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Table V'), (T.direct V').Binds τ tab ε

/-! ## The self-binding key -/
/-- Any two functions of the point and the key, each masked by a random matrix times the lifted key `w k`. -/
@[reducible] def masked (S : Type) {C : Type} [Fintype C] [Nonempty C] {m₁ m₂ l : ℕ} (z₁ : C → K → Bits m₁) (z₂ : C → K → Bits m₂)
    (w : K → Bits l) : Stages :=
  ⟨S, K, C, Matrix (Fin m₁) (Fin l) F2, Matrix (Fin m₂) (Fin l) F2, Bits m₁, Bits m₂,
    fun c M k => z₁ c k + M *ᵥ w k, fun c M k => z₂ c k + M *ᵥ w k⟩
/-- Two lanes and a byte. -/
abbrev Key := Ascon.Lane F2 × Ascon.Lane F2 × Bits 8
/-- The 200 bits (k₁, k₂, k₁ AND k₂, k₃). -/
def lift (k : Key) : Bits 200 := fun c =>
  if c.val < 64 then k.1 c.val else if c.val < 128 then k.2.1 c.val else if h : c.val < 192 then k.1 c.val * k.2.1 c.val
  else k.2.2 ⟨c.val - 192, by omega⟩
/-- The state (k₁, 0, k₃, 0, k₂). -/
def place (k : Key) : Ascon.State F2 := ![k.1, 0, fun j => if h : j.val < 8 then k.2.2 ⟨j.val, h⟩ else 0, 0, k.2.1]
/-- The two halves of a state, where bit `j` of lane `i` has the number `64 i + j`. -/
def half (b : Fin 2) (s : Ascon.State F2) : Bits 160 := fun i =>
  s ⟨(160 * b.val + i.val) / 64, by omega⟩ (160 * b.val + i.val : ℕ)
/-- The key of the Ascon VRF, with `f` in the place of `P₁₁ = Ascon.fwd 0 11`. -/
abbrev selfBinding (f : Ascon.State F2 → Ascon.State F2) : Stages :=
  masked (Bits 128) (fun h k => half 0 (f (h + place k))) (fun h k => half 1 (f (h + place k))) lift
/-- **Theorem A.** -/
def TheoremA : Prop :=
  (∀ (S K C : Type) [Fintype K] [Fintype C] [Nonempty C] (m₁ m₂ l r : ℕ) (z₁ : C → K → Bits m₁) (z₂ : C → K → Bits m₂) (w : K → Bits l),
    w.Injective → (masked S z₁ z₂ w).Binds
      (max (Fintype.card K ^ (r + 2) / (r + 2).factorial / 2 ^ (m₁ * (r + 1))) ((2 ^ r).choose 2 / 2 ^ m₂))) ∧
  ∀ f, (selfBinding f).Binds (1 / 2 ^ 141)
/-- The two matrices, stacked, are one to one but for a chance of 2^-120. -/
def Stacked : Prop := mass (unif (Matrix (Fin 320) (Fin 200) F2)) {M | ¬ Function.Injective M.mulVec} ≤ 1 / 2 ^ 120

/-! ## Maps from a cipher in counter mode -/
/-- The blocks `ctr i`, encrypted under a 256-bit digest, are read as a map. -/
def stream {n : ℕ} {A : Type} (ctr : Fin n → Bits 128) (read : (Fin n → Bits 128) → A) (d : Bits 256) :
    Prog ((Bits 256 × Bool × Bits 128) ⊕ Z') (Two (fun _ => Bits 128) V') A :=
  read <$> each n fun i => left (call (R := fun _ : Bits 256 × Bool × Bits 128 => Bits 128) (d, true, ctr i))
/-- With AES-256 as an ideal cipher, beside any further side oracles. Calls of the cipher are free. -/
def Stages.BindsStreamed (T : Stages) {n₁ n₂ : ℕ} (c₁ : Fin n₁ → Bits 128) (r₁ : (Fin n₁ → Bits 128) → T.A₁) (c₂ : Fin n₂ → Bits 128)
    (r₂ : (Fin n₂ → Bits 128) → T.A₂) (ε : ℝ) : Prop := ∀ (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Table V'),
  Expand.Binds (T := T) ⟨Bits 256, Bits 256, stream c₁ r₁, stream c₂ r₂⟩
    (pair (unif (Bits 256 → Equiv.Perm (Bits 128))) τ) (tabs cipher tab) ε
/-- A counter as a little-endian block. -/
def counter (n : Fin 320) : Bits 128 := fun b => if n.val.testBit b then 1 else 0
/-- Row `i` is the first 200 bits of the blocks `2 i` and `2 i + 1` (rust/src/ascon/commitment.rs, `draw_matrix`). -/
def rows (y : Fin 320 → Bits 128) : Matrix (Fin 160) (Fin 200) F2 := fun i c =>
  y ⟨2 * i.val + c.val / 128, by omega⟩ ⟨c.val % 128, by omega⟩
/-- **Theorem A as the code runs it.** -/
def TheoremACounter : Prop := ∀ f, (selfBinding f).BindsStreamed counter rows counter rows (1.01 / 2 ^ 141)
end Vrf.Symmetric.Keys
