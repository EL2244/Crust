import Vrf.Vole.Aes.Main
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole.Aes

section
open Classical Common Finset Equiv Cipher
/-- The count, and the sets at which it is read. -/
theorem heads_count :
  (∀ (G : Gadget) (Y M : ℕ) (x l : Fin G.τ → ℕ) (W : ℝ), 0 < G.τ → M < 1024 →
  (∀ i, 2 ≤ l i ∧ l i ≤ G.n i ∧ G.n i < 128 ∧ M ≤ x i ∧ x i ≤ 512) →
  (∀ k, ((6 * M * 2 ^ (G.n k + 1) * ∏ i ∈ univ.erase k, usual M (x i) (l i) (G.n i + 1) : ℕ) : ℝ) ≤ W) →
  Holds G Y W (err G Y M x l)) ∧
  (At 9 112 136 122.5 ∧ At 14 117 152 128 ∧ At 7 109 136 118.7) ∧
  (∀ s ∈ [(11, 115), (11, 114), (10, 114), (10, 112), (9, 112), (8, 110), (7, 110), (7, 109), (7, 106), (5, 104)],
  At s.1 s.2 136 126.3) ∧
  (At 14 117 152 128.8 ∧ At 11 113 136 128.8) ∧
  (∀ τ ≤ 12, ∀ b ≤ 116, 3 ≤ b / τ → b ≤ 22 * τ → At τ b 136 128.8) ∧
  (∀ (P : Params) (W ε : ℝ), P.Ok → Holds P.G (2 ^ P.c) W ε → ∀ σ : Dg,
  Core.mass (unif ((Blk → Perm Blk) × (Dg → Perm Blk)))
    {ω | ∃ h F, W < (Count.pointSet (ops P) (tables P h ω) σ F).ncard} ≤ ε) ∧
  (∀ (P : Params) τ b c B, P.Ok → Shares P.G τ b → c ≤ P.c → At τ b c B → ∀ σ : Dg,
  Core.mass (unif ((Blk → Perm Blk) × (Dg → Perm Blk)))
    {ω | ∃ h F, (2 : ℝ) ^ B < (Count.pointSet (ops P) (tables P h ω) σ F).ncard} ≤ 2 ^ (-140 : ℝ)) ∧
  (∀ (G : Gadget) (Y : ℕ) (W ε : ℝ), Holds G Y W ε ↔
  (∀ (Tail Pad Com : Type) [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] (dm ln : ℕ)
    (R : Rel G.K (Fin 128 ⊕ Tail) Pad) (cut : Blk × Blk → Com), Level cut → Fintype.card Com = Y →
    risk G Tail Pad dm ln R cut W ≤ ε ∧
    ∀ (Salt : Type) [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt), riskDerived G Tail Pad dm ln R cut e σ W ≤ ε)) ∧
  (∀ (τ b c : ℕ) (B : ℝ), At τ b c B ↔
  (∀ G, Shares G τ b → ∀ c' ≥ c, Holds G (2 ^ c') (2 ^ B) (2 ^ (-140 : ℝ)))) ∧
  (∀ (G : Gadget) (τ b : ℕ), Shares G τ b ↔
  (G.τ = τ ∧ ∀ i, G.n i + 1 = b / τ + if i.val < b % τ then 1 else 0)) ∧
  (∀ (G : Gadget) (Y : ℝ) (M : ℕ) (x l : Fin G.τ → ℕ), err G Y M x l =
  (∑ i, (aes Y).wide M (G.n i + 1) + ∑ i, ∑ j with j < i, (aes Y).odd M (x i) (l i) (G.n i + 1) * (aes Y).odd M (x j) (l j) (G.n j + 1) :
    ℝ)) ∧
  (∀ {Com : Type} [Fintype Com] (cut : Blk × Blk → Com), Level cut ↔
  (∀ y, #{z | cut z = y} * Fintype.card Com = 2 ^ 256)) ∧
  (∀ (M x l D : ℕ), usual M x l D =
  (2 ^ (D - l) * (2 ^ l + 2 * x + 2 * M) : ℕ)) ∧
  (∀ (Y : ℝ), aes Y =
  (⟨2 ^ 128, Y, 1 / (2 ^ 128 - 1024), (2 ^ 128 / (2 ^ 128 - 1024)) ^ 2 / Y⟩ : Rates)) :=
  ⟨Main.count,
    Main.crate,
    Main.sets,
    Main.quick,
    Main.edge,
    Main.inUse,
    Main.used,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Finset Equiv Cipher
variable (G : Gadget) (Tail Pad : Type) {Com : Type} [Fintype Tail] [Fintype Pad] [Fintype Com] [Inhabited Com] (dm ln : ℕ)
  (R : Rel G.K (Fin 128 ⊕ Tail) Pad) (cut : Blk × Blk → Com)
/-- The event and its two chances. -/
theorem terms_count :
  (∀ {Z : Type} {V : Z → Type} (O : Ops (S := G.lean (Fin 128) Tail Pad Com dm ln) R Z V) (g : (z : Z) → V z)
    (σ : O.Salt) (E : Slot G → Perm Blk), Ciphers cut O g σ E ↔
  ((∃ T, O.T = leanTrees G T ∧ ∀ i (t : Fin (G.n i)) j s, val g (T σ i t j s) = E ⟨i, .inl t⟩ (s + idx j) + orth s) ∧
  ∀ i j s, (val g (O.leaf σ i j s)).1 =
    cut (E ⟨i, .inr 0⟩ (s + idx j) + E ⟨i, .inr 1⟩ (s + idx j), E ⟨i, .inr 0⟩ (s + idx j) + E ⟨i, .inr 2⟩ (s + idx j)))) ∧
  (∀ (E : Slot G → Perm Blk) (W : ℝ), Few G Tail Pad dm ln R cut E W ↔
  (∀ (Z : Type) (V : Z → Type) (O : Ops (S := G.lean (Fin 128) Tail Pad Com dm ln) R Z V) g σ, Ciphers cut O g σ E →
    ∀ F, ((Count.pointSet O g σ F).ncard : ℝ) ≤ W)) ∧
  (∀ (W : ℝ), risk G Tail Pad dm ln R cut W =
  (Core.mass (unif (Slot G → Perm Blk)) {E | ¬ Few G Tail Pad dm ln R cut E W} : ℝ)) ∧
  (∀ {Salt : Type} [Fintype Salt] (e : Slot G ↪ Blk) (σ : Salt) (W : ℝ), riskDerived G Tail Pad dm ln R cut e σ W =
  (Core.mass (unif ((Blk → Perm Blk) × (Salt → Perm Blk)))
    {ω | ¬ Few G Tail Pad dm ln R cut (fun k => ω.1 (ω.2 σ (e k))) W} : ℝ)) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Finset Function
open scoped BigOperators
variable {Ω A Com : Type} [Fintype Ω] [AddCommGroup A] [Fintype A] [Fintype Com] (F : Form A) (tab : Ω → Tab A Com) (p q : ℝ) (k : ℕ)
/-- Facts 1 to 3 and Lemma B. -/
theorem heads_facts :
  (∀ (Ω A Com : Type) [Fintype Ω] [Nonempty Ω] [AddCommGroup A] [Fintype A] [Fintype Com] (F : Form A)
  (tab : Ω → Tab A Com) (p q : ℝ) (k : ℕ), Rand tab F.D p q k → 0 ≤ q → 1 ≤ Fintype.card A * p →
  Fact1 F tab q k ∧ Fact2 F tab p ∧ Fact3 F tab p) ∧
  (∀ (A Com : Type) [AddCommGroup A] [Fintype A] (F : Form A) (w : Tab A Com) (Γ : List Bool → Com) (M : ℕ),
  (∀ x l, F.Ordinary w M x l → 2 ≤ l → l < F.D → M ≤ x → F.opens w Γ F.D [] ≤ usual M x l F.D) ∧
  (F.Wide w M → 3 ≤ F.D → F.opens w Γ F.D [] ≤ 6 * M * 2 ^ F.D)) ∧
  (Fact1 F tab q k ↔
  (∀ M, M + 1 ≤ k →
  pr (fun ω => ¬ F.Cap (tab ω) M 0) ≤ Fintype.card Com * (Fintype.card A * q) ^ (M + 1) / (M + 1).factorial)) ∧
  (Fact2 F tab p ↔
  (∀ (M : ℕ) π, let x := Fintype.card A * p; let c (n h : ℕ) (ω : Ω) := F.Cap (tab ω) n h
  let twins (n h : ℕ) (ω : Ω) := ∃ u, n ≤ F.cls (tab ω) h π u
  (F.At 1 π → pr (fun ω => c M 0 ω ∧ twins 3 1 ω) ≤ (x * M) ^ 2 * (M ^ 2 * p) ∧
    pr (fun ω => c M 0 ω ∧ twins 4 1 ω) ≤ (x * M) ^ 2 * (M ^ 2 * p) ^ 2) ∧
  (F.At 2 π → pr (fun ω => (c M 0 ω ∧ c 3 1 ω) ∧ twins 2 2 ω) ≤ (x * M) ^ 2 * (6 * x * p) ∧
    pr (fun ω => (c M 0 ω ∧ c 3 1 ω) ∧ twins 3 2 ω) ≤ (x * M) ^ 2 * (54 * x * p ^ 2)) ∧
  (F.At 3 π → pr (fun ω => ((c M 0 ω ∧ c 3 1 ω) ∧ c 2 2 ω) ∧ twins 2 3 ω) ≤ (x * M) ^ 2 * (24 * x ^ 2 * p ^ 2)))) ∧
  (Fact3 F tab p ↔
  (∀ π ≠ [], ∀ ρ₁ : List Bool, ρ₁.length + π.length ≤ F.D → let x := Fintype.card A * p
  let a (u : A) (ρ : List Bool) (ω : Ω) := F.arg (tab ω) π u ρ
  (∀ y, ∑ u, pr (fun ω => a u ρ₁ ω = y) ≤ x) ∧ ∀ ρ₂, ρ₁ ≠ ρ₂ → ρ₁.length = ρ₂.length →
    ∑ u, pr (fun ω => a u ρ₁ ω = a u ρ₂ ω) ≤ 2 * x ^ 2 ∧ (∀ y y', ∑ u, pr (fun ω => a u ρ₁ ω = y ∧ a u ρ₂ ω = y') ≤ 3 * x ^ 2 * p) ∧
    ∀ ρ₃, ρ₁ ≠ ρ₃ → ρ₂ ≠ ρ₃ → ρ₁.length = ρ₃.length → ∑ u, pr (fun ω => a u ρ₁ ω = a u ρ₂ ω ∧ a u ρ₁ ω = a u ρ₃ ω) ≤ 3 * x ^ 2 * p)) :=
  ⟨Main.facts,
    Main.lemmaB,
    .rfl,
    .rfl,
    .rfl⟩
end
end Vrf.Vole.Aes
