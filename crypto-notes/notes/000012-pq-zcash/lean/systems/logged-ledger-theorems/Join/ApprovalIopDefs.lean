import LayoutProtocol.ProtocolDefs
/-! The approval's IOP (with pad gates): definitions. B = Σ, L the field of r, δ and parts, κ a basis of L over B.
Rows: H masks of R; D data rows (wires, Q, pads); Fin 2 × U the mask of W. W is sent by its coordinates on κ. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

section code
variable {B H W G : Type} [Field B] [Fintype B] [Fintype H] [Fintype W] [Fintype G]
/-- Γ v is uniform for v ≠ 0 (only the upper bound is used). -/
def Univ (Γ : G → (W → B) →ₗ[B] (H → B)) : Prop :=
  ∀ v ≠ 0, ∀ c, ClaimLayer.Pr (fun g => Γ g v = c) ≤ 1 / (Fintype.card B : ℝ) ^ Fintype.card H
def Low {ι : Type} (d : ℕ) (φ : ι → B[X]) : Prop := ∀ i, (φ i).natDegree ≤ d
def FitR (Γ : (W → B) →ₗ[B] (H → B)) (R : H → B[X]) (a : B) (u : (H → B) × (W → B)) : Prop :=
  ∀ h, (R h).eval a = u.1 h + Γ u.2 h
def On (φ : W → B[X]) (a : B) (u : W → B) : Prop := ∀ i, (φ i).eval a = u i
/-- Every R that fits A or more columns fits columns of one tuple. -/
def GoodΓ (Xs : Finset B) (d A : ℕ) (U : B → (H → B) × (W → B)) (Γ : (W → B) →ₗ[B] (H → B)) : Prop :=
  ∀ R, Low d R → ∀ T ⊆ Xs, A ≤ #T → (∀ a ∈ T, FitR Γ R a (U a)) → ∃ φ, Low d φ ∧ ∀ a ∈ T, On φ a (U a).2
noncomputable def epsA (N d A q η : ℕ) : ℝ := N.choose (d + 2) / (q : ℝ) ^ η * min 1 ((d + 2) / (A.choose (d + 1) : ℝ))
noncomputable def Lam (N d A : ℕ) : ℝ := N.choose (d + 1) / (A.choose (d + 1) : ℝ)
/-- Dec: a tuple of degree at most d that misses at most (#𝒜 - d - 1)/2 of the columns on 𝒜. -/
noncomputable def Dec (d : ℕ) (𝒜 : Finset B) (u : B → W → B) : W → B[X] :=
  Classical.epsilon fun φ => Low d φ ∧ #𝒜 + (d + 1) ≤ 2 * #{a ∈ 𝒜 | On φ a (u a)}
end code

/-- What the outer layer reads of gates, pads and claims: weights of the parts (they may read the sent parts),
the test, the relation on symbols. C is the type of the coins r. -/
structure Inner (B L D I P C : Type) where
  a : C → (P → L) → P → D → I → L
  test : C → (P → L) → Prop
  Wit : (D → I → B) → Prop

section outer
variable {B L H D U I P C E G St Pt Ω : Type} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype H]
  [Fintype D] [Fintype U] [Fintype I] [Fintype P] [Fintype C] [Fintype E] [Fintype G] [Fintype St] [Fintype Pt] [Fintype Ω] {l : ℕ}
abbrev Rw (D U : Type) := D ⊕ Fin 2 × U
abbrev Col (B H D U : Type) := (H → B) × (Rw D U → B)
variable (n : Inner B L D I P C)
/-- The sent parts are the true ones on the symbols t. -/
def Inner.True (r : C) (y : P → L) (t : D → I → B) : Prop := ∀ p, y p = ∑ i, ∑ ω, t i ω • n.a r y p i ω
/-- A non-witness passes the test on true parts for few r. -/
def Inner.Sound (ε : ℝ) : Prop := ∀ t, ¬ n.Wit t → ClaimLayer.Pr (fun r => ∃ y, n.True r y t ∧ n.test r y) ≤ ε
/-- An honest filling: pads range over S, fixed before the coins, and the parts run once through the test's solutions. -/
structure Inner.Fill (Pad : Type) where
  S : Set Pad
  t : Pad → D → I → B
  y : C → Pad → P → L
  tru : ∀ r, ∀ π ∈ S, n.True r (y r π) (t π)
  bij : ∀ r, Set.BijOn (y r) S {y | n.test r y}
/-- The batching coins miss any fixed value on a nonzero error. -/
def Evades (dl : E → P → L) (ε : ℝ) : Prop :=
  ∀ err : P → L, err ≠ 0 → ∀ c, ClaimLayer.Pr (fun θ => ∑ p, dl θ p * err p = c) ≤ ε
variable (κ : Module.Basis U B L) (x : I → B) (M : B[X]) (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (d : ℕ)
  (pt : St × Pt ↪ B) (draw : Ω → ClaimLayer.Coin7 St Pt l)
/-- The prefix before the last coin. -/
structure Pre (B L H U P C G : Type) [Field B] where
  g : G
  r : C
  R : H → B[X]
  y : P → L
  δ : P → L
  W : U → B[X]
noncomputable def wt (r : C) (y δ : P → L) (i : D) (u : U) : B[X] :=
  Lagrange.interpolate univ x fun ω => κ.repr (∑ p, δ p * n.a r y p i ω) u
def Fits (c : Pre B L H U P C G) (a : B) (v : Col B H D U) : Prop := FitR (Γ c.g) c.R a v ∧
  ∀ u, (c.W u).eval a = v.2 (.inr (0, u)) + M.eval a * v.2 (.inr (1, u)) +
    ∑ i, (wt n κ x c.r c.y c.δ i u).eval a * v.2 (.inl i)
def Clear (c : Pre B L H U P C G) : Prop := Low d c.R ∧ n.test c.r c.y ∧ Low (d + Fintype.card I) c.W ∧
  ∀ u, ∑ ω, (c.W u).eval (x ω) = κ.repr (∑ p, c.δ p * c.y p) u
def Acc (c : Pre B L H U P C G) (O : B → Col B H D U) (𝒜 : Finset B) (ω : Ω) : Prop :=
  Clear n κ x d c ∧ ClaimLayer.Opens pt (draw ω) fun a => a ∈ 𝒜 ∧ Fits n κ x M Γ c a (O a)
def syms (φ : Rw D U → B[X]) : D → I → B := fun i ω => (φ (.inl i)).eval (x ω)
/-- cov(A-1) ≤ ε -/
def Cov (A : ℕ) (ε : ℝ) : Prop :=
  ∀ Gd : B → Prop, #{a ∈ univ.map pt | Gd a} < A → ClaimLayer.Pr (fun ω => ClaimLayer.Opens pt (draw ω) Gd) ≤ ε
/-- Bad sets ignore 𝒜; one tuple, named by R, carries a witness and all columns that fit R; over A - 1 fit in 𝒜. -/
def Knows (dl : E → P → L) (A : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ O : B → Col B H D U, ClaimLayer.Off (ε 0) fun o : G × C => ∀ R y, ∃ φ : Rw D U → B[X], ClaimLayer.Off (ε 1) fun θ : E =>
  ∀ W 𝒜, ε 2 < ClaimLayer.Pr (Acc n κ x M Γ d pt draw ⟨o.1, o.2, R, y, dl θ, W⟩ O 𝒜) →
    n.Wit (syms x φ) ∧ Low d φ ∧ (∀ a ∈ univ.map pt, FitR (Γ o.1) R a (O a) → On φ a (O a).2) ∧
    A ≤ #{a ∈ univ.map pt | a ∈ 𝒜 ∧ Fits n κ x M Γ ⟨o.1, o.2, R, y, dl θ, W⟩ a (O a)}
/-- The honest messages from masks μ of R and rows φ. -/
noncomputable def honR (g : G) (μ : H → B[X]) (φ : Rw D U → B[X]) (h : H) : B[X] :=
  μ h + ∑ i, Polynomial.C (Γ g (Pi.single i 1) h) * φ i
noncomputable def honW (r : C) (y δ : P → L) (φ : Rw D U → B[X]) (u : U) : B[X] :=
  φ (.inr (0, u)) + M * φ (.inr (1, u)) + ∑ i, wt n κ x r y δ i u * φ (.inl i)
/-- The prover's coins. -/
def Tapes {Pad : Type} (F : n.Fill Pad) : Set (Pad × (H → B[X]) × (Rw D U → B[X])) :=
  {z | z.1 ∈ F.S ∧ Low d z.2.1 ∧ Low d z.2.2 ∧ syms x z.2.2 = F.t z.1 ∧
    ∀ u, ∑ ω, (z.2.2 (.inr (0, u)) + M * z.2.2 (.inr (1, u))).eval (x ω) = 0}
/-- The whole view at the opened points T, and the set of accepted views (free of the witness). -/
noncomputable def view {Pad : Type} (F : n.Fill Pad) (g : G) (r : C) (δ : P → L) (T : Finset B)
    (z : Pad × (H → B[X]) × (Rw D U → B[X])) : Pre B L H U P C G × (T → Col B H D U) :=
  (⟨g, r, honR Γ g z.2.1 z.2.2, F.y r z.1, δ, honW n κ x M r (F.y r z.1) δ z.2.2⟩,
    fun a => (fun h => (z.2.1 h).eval a.1, fun i => (z.2.2 i).eval a.1))
def Views (g : G) (r : C) (δ : P → L) (T : Finset B) : Set (Pre B L H U P C G × (T → Col B H D U)) :=
  {v | v.1.g = g ∧ v.1.r = r ∧ v.1.δ = δ ∧ Clear n κ x d v.1 ∧ ∀ a : T, Fits n κ x M Γ v.1 a.1 (v.2 a)}
end outer

/-- Gates x b = c at the points p (pad gates among them), the quotient and the claims, as functions of the symbols T;
e, f, v as V forms them from coins and parts (public terms included). S indexes the repetitions; r σ lies in Rs σ. -/
structure Gates (B L T P S Gt : Type) (m : ℕ) [Field B] where
  p : Gt ↪ B
  (x b c : T → Gt → B)
  Q : T → B[X]
  cl : Fin m → T → L
  Rs : S → Finset L
  (e f v : (∀ σ, Rs σ) → (P → L) → S → L)
namespace Gates
variable {B L T P S Gt : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype Gt] (Z : Gates B L T P S Gt m)
noncomputable def at' (w : Gt → B) (ρ : L) : L := aeval ρ (Lagrange.interpolate univ Z.p w)
noncomputable def van (ρ : L) : L := aeval ρ (Lagrange.nodal univ Z.p)
def Wit (t : T) : Prop := (∀ g, Z.x t g * Z.b t g = Z.c t g) ∧ ∀ i, Z.cl i t = 0
def test (r : ∀ σ, Z.Rs σ) (y : P → L) : Prop := ∀ σ, Z.v r y σ = Z.e r y σ * Z.f r y σ
/-- The values of e, f, v on the symbols t. -/
def Vals (r : ∀ σ, Z.Rs σ) (y : P → L) (t : T) : Prop := ∀ σ,
  Z.e r y σ = Z.at' (Z.x t) (r σ) ∧ Z.f r y σ = Z.at' (Z.b t) (r σ) ∧
  Z.v r y σ = Z.at' (Z.c t) (r σ) + Z.van (r σ) * aeval (r σ : L) (Z.Q t) +
    Z.van (r σ) ^ 2 * ∑ i : Fin m, (r σ : L) ^ (i : ℕ) * Z.cl i t
end Gates
/-- The inner layer of the approval's IOP for weights a. -/
def Gates.inner {B L D I P S Gt : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype Gt]
    (Z : Gates B L (D → I → B) P S Gt m) (a : (∀ σ, Z.Rs σ) → P → D → I → L) : Inner B L D I P (∀ σ, Z.Rs σ) :=
  ⟨fun r _ => a r, Z.test, Z.Wit⟩
end LoggedLedger.ApprovalProof
