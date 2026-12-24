import LayoutProtocol.ProtocolDefs
/-! Definitions for column knowledge with a decoder, for provers as strategies, and for the instances. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer
section
variable {F B K W L G V J I V' St Pt Ω : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [Fintype B] [Fintype K] [Fintype W] [Fintype V] [Fintype J] [Fintype I] [Fintype V']
  [Fintype St] [Fintype Pt] [Fintype Ω] {s dd dl μ k₀ t : ℕ}
  (x : First B K W L G V s dd) (y : Layout F B J μ k₀) (n : Inner F K W J I V' dl)
  (τ : K →ₗ[B] B) (𝓘 : Finset W) (iM : W) (pt : St × Pt ↪ B) (draw : Ω → Coin7 St Pt t)

/-- The prefix c = (ρ_1, m_2, …, ρ_6, m_7). -/
structure Pre (B V : Type) [Field B] (s : ℕ) (n : Inner F K W J I V' dl) (𝓘 : Finset W) where
  o : Coin1 K V s
  η : Rg o.1
  l : V' → K
  P₁ : K[X]
  r₁ : {r // r ∉ n.D 0}
  P₂ : K[X]
  r₂ : {r // r ∉ n.D 1}
  P₃ : K[X]
  r₃ : {r // r ∉ n.D 2}
  v : K[X]
  v₀ : K[X]
  c : Coin6 F B K 𝓘 s
  z : B[X]

/-- The last coin ω is accepted and opens only columns of 𝒜. -/
def Acc (c : Pre B V s n 𝓘) (U : B → W → B) (𝒜 : Finset B) (ω : Ω) : Prop :=
  Checks y n c.l c.P₁ c.P₂ c.P₃ (c.r₁, c.r₂, c.r₃) c.v c.v₀ c.c.1.1.1 c.c.1.2.1 c.z ∧
    Opens pt (draw ω) fun a => a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM c.o c.η (c.r₁, c.r₂, c.r₃) c.c c.z a (U a)

/-- The polynomial part of some solution of the system of one row. -/
noncomputable def solve (k b : ℕ) (T : Finset B) (u : B → B) : B[X] :=
  if h : ∃ a : B[X] × B[X], Sol k b T u a.1 a.2 then h.choose.2 / h.choose.1 else 0

/-- Dec(c, f|𝒜): solve, row by row, on the agreeing columns of 𝒜, and apply pp. -/
noncomputable def Dec (p e : ℕ) (c : Pre B V s n 𝓘) (𝒜 : Finset B) (u : 𝒜 → W → B) : W → J → F[X] :=
  let u' : B → W → B := fun a => if h : a ∈ 𝒜 then u ⟨a, h⟩ else 0
  let T := {a ∈ univ.map pt | a ∈ 𝒜 ∧ Agr x y n τ 𝓘 iM c.o c.η (c.r₁, c.r₂, c.r₃) c.c c.z a (u' a)}
  y.pp fun i => solve (μ * k₀) (p + (e - 1) + (#T - Delta (μ * k₀) p e) / 2) T fun a => u' a i

/-- Column knowledge with a decoder: bad sets B_i(f, ρ_1, m_2, …, m_i) of density at most ε i, and Dec. -/
def CK (p e : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ (B₁ : (B → W → B) → Coin1 K V s → Prop)
    (B₂ : (B → W → B) → ∀ o : Coin1 K V s, Rg o.1 → (V' → K) → Prop)
    (B₃ : (B → W → B) → ∀ o : Coin1 K V s, Rg o.1 → (V' → K) → K[X] → {r // r ∉ n.D 0} → Prop)
    (B₄ : (B → W → B) → ∀ o : Coin1 K V s, Rg o.1 → (V' → K) → K[X] → {r // r ∉ n.D 0} → K[X] →
      {r // r ∉ n.D 1} → Prop)
    (B₅ : (B → W → B) → ∀ o : Coin1 K V s, Rg o.1 → (V' → K) → K[X] → {r // r ∉ n.D 0} → K[X] →
      {r // r ∉ n.D 1} → K[X] → {r // r ∉ n.D 2} → Prop)
    (B₆ : (B → W → B) → ∀ o : Coin1 K V s, Rg o.1 → (V' → K) → K[X] → {r // r ∉ n.D 0} → K[X] →
      {r // r ∉ n.D 1} → K[X] → {r // r ∉ n.D 2} → K[X] → K[X] → Coin6 F B K 𝓘 s → Prop),
    (∀ U, Pr (B₁ U) ≤ ε 1) ∧ (∀ U o η, Pr (B₂ U o η) ≤ ε 2) ∧ (∀ U o η l P₁, Pr (B₃ U o η l P₁) ≤ ε 3) ∧
    (∀ U o η l P₁ r₁ P₂, Pr (B₄ U o η l P₁ r₁ P₂) ≤ ε 4) ∧
    (∀ U o η l P₁ r₁ P₂ r₂ P₃, Pr (B₅ U o η l P₁ r₁ P₂ r₂ P₃) ≤ ε 5) ∧
    (∀ U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀, Pr (B₆ U o η l P₁ r₁ P₂ r₂ P₃ r₃ v v₀) ≤ ε 6) ∧
    ∀ (U : B → W → B) (c : Pre B V s n 𝓘), ¬ B₁ U c.o → ¬ B₂ U c.o c.η c.l → ¬ B₃ U c.o c.η c.l c.P₁ c.r₁ →
      ¬ B₄ U c.o c.η c.l c.P₁ c.r₁ c.P₂ c.r₂ → ¬ B₅ U c.o c.η c.l c.P₁ c.r₁ c.P₂ c.r₂ c.P₃ c.r₃ →
      ¬ B₆ U c.o c.η c.l c.P₁ c.r₁ c.P₂ c.r₂ c.P₃ c.r₃ c.v c.v₀ c.c →
      ∀ 𝒜 : Finset B, ε 7 < Pr (Acc x y n τ 𝓘 iM pt draw c U 𝒜) →
        n.Wit (Dec x y n τ 𝓘 iM pt p e c 𝒜 fun a => U a)

/-- A prover: an oracle, then messages that read the earlier coins. -/
structure Strat (F B K W V V' : Type) [Field F] [Field B] [Field K] [Algebra F K] (s : ℕ) (𝓘 : Finset W) where
  U : B → W → B
  η : ∀ o : Coin1 K V s, Rg o.1
  P₁ : Coin1 K V s → (V' → K) → K[X]
  P₂ : Coin1 K V s → (V' → K) → K → K[X]
  P₃ : Coin1 K V s → (V' → K) → K → K → K[X]
  v : Coin1 K V s → (V' → K) → K → K → K → K[X]
  v₀ : Coin1 K V s → (V' → K) → K → K → K → K[X]
  z : Coin1 K V s → (V' → K) → K → K → K → Coin6 F B K 𝓘 s → B[X]

/-- The chance, over all seven coins, that the verifier accepts the prover σ. -/
noncomputable def wins (σ : Strat F B K W V V' s 𝓘) : ℝ :=
  Pr fun ((o, l, r₁, r₂, r₃, c, ω) : Coin1 K V s × (V' → K) × {r // r ∉ n.D 0} × {r // r ∉ n.D 1} ×
      {r // r ∉ n.D 2} × Coin6 F B K 𝓘 s × Ω) =>
    Acc x y n τ 𝓘 iM pt draw ⟨o, σ.η o, l, σ.P₁ o l, r₁, σ.P₂ o l r₁, r₂, σ.P₃ o l r₁ r₂, r₃,
      σ.v o l r₁ r₂ r₃, σ.v₀ o l r₁ r₂ r₃, c, σ.z o l r₁ r₂ r₃ c⟩ σ.U univ ω

/-- A toy relation: entry 0 of the bit row (i₀, j₀) equals a. -/
noncomputable def toy (F : Type) [Field F] [Algebra F K] (i₀ : W) (j₀ : J) (a : K) : Inner F K W J Unit Unit 8 where
  D _ := {0}
  dg _ := 0
  lam _ := Finsupp.single () 1
  monos := ⟨fun _ _ _ => rfl, by simp, by simp⟩
  lhs _ w := algebraMap F K ((w i₀ j₀).coeff 0)
  y _ := a
  c0 _ := 0
  Φ w l _ _ _ := l () * algebraMap F K ((w i₀ j₀).coeff 0)
  γ _ i j := if j = j₀ then if i = i₀ then 1 else 0 else 0
  γ0 _ := 0
  fin l _ v _ := l () * v.coeff 0
  deg0 _ _ _ _ := ⟨C _, (natDegree_C _).le, fun _ => eval_C⟩
  deg1 _ _ _ _ := ⟨C _, (natDegree_C _).le, fun _ => eval_C⟩
  deg2 _ _ _ _ := ⟨C _, (natDegree_C _).le, fun _ => eval_C⟩
  grid _ _ := by simp [monv]
  last _ _ _ := by simp [comb]
end

/-- F_(2^b) and its extension of degree g. -/
abbrev Bf (b : ℕ) := GaloisField 2 b
abbrev Kf (b g : ℕ) [NeZero g] := FiniteField.Extension (Bf b) 2 g
noncomputable instance (b : ℕ) : Fintype (Bf b) := Fintype.ofFinite _
noncomputable instance (b g : ℕ) [NeZero g] : Fintype (Kf b g) := Fintype.ofFinite _

/-- The protocol exists over F_2 ⊂ F_(2^b) ⊂ F_(2^(bg)) with dd full groups of rows beside the masks, ns strata of np points and uniform draws; for the toy relation on a row of some group a₀, each bit a is proved by some prover with chance at least cmp, and for a outside F_2 (such a exist) every prover wins with chance at most snd. -/
def Instance (b g : ℕ) [NeZero g] (μ k₀ dd t s ns np : ℕ) (cmp snd : ℝ) : Prop :=
  ∃ (x : First (Bf b) (Kf b g) (Option (Fin dd) × Fin g) (Fin g) (Fin dd) Unit s dd)
    (y : Layout (ZMod 2) (Bf b) (Fin b × Fin μ) μ k₀) (τ : Kf b g →ₗ[Bf b] Bf b)
    (pt : Fin ns × Fin np ↪ Bf b) (a₀ : Fin dd) (j₀ : Fin b × Fin μ),
    (∀ i, x.num i = i) ∧ (∃ a : Kf b g, a ≠ 0 ∧ a ≠ 1) ∧ ∀ 𝓘 : Finset (Option (Fin dd) × Fin g),
    (∀ a : Kf b g, a = 0 ∨ a = 1 → ∃ σ, cmp ≤ wins x y (toy (ZMod 2) (some a₀, 0) j₀ a) τ 𝓘 (none, 0) pt
      (id : Coin7 (Fin ns) (Fin np) t → _) σ) ∧
    ∀ a : Kf b g, a ≠ 0 → a ≠ 1 → ∀ σ, wins x y (toy (ZMod 2) (some a₀, 0) j₀ a) τ 𝓘 (none, 0) pt
      (id : Coin7 (Fin ns) (Fin np) t → _) σ ≤ snd
end ClaimLayer
