import Vrf.Vole.CipherSound.Main
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole.Cipher

section
open Classical Common Qrom Select Fintype
open Quantum (Tabled)
/-- Theorem B in all its forms. -/
theorem heads_sound :
  (∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  ∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
  (ops P).cheats (ideal P) D E p ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  (∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  (ops P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000) ∧
  (∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε) (St W K : Type) (U : Outer P.R St W K) F once t
  (G : Type) (RG : G → Type) (E : Env G RG) B, P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ → U.Dooms D →
  let x := ((ops P).system F U once t).sound (Core.beside E (ideal P)) B
  (∀ h : ℕ, Law.Calls Sum.isRight B h → let N : ℝ := h + nv P + 13
    x ≤ N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Quantum.Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
    let W := Core.work q d (h + nv P + 1); x ≤ W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000) ∧
  (∀ (P : Params) (ε B : ℝ) (D : P.R.Doom ε), P.Sound → B ≤ 128.8 →
  Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ)) → max 2 (P.dm + 1) * P.thr * 2 ^ 64 ≤ card P.G.Chal →
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
    (ops P).cheats (ideal P) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
  (ops P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W / 2 ^ 139 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12) ∧
  (∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Names P RX) ρ (E : Env G RG) p, P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheats D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheats D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000) ∧
  (∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Split P RX) ρ (E : Env G RG) p, P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheats D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheats D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000) ∧
  (∀ (P : Params) (ε n ρ : ℝ) (D : P.R.Doom ε), P.dm = 0 → P.nh = 0 → P.Sound → Aes.Holds P.G (2 ^ P.c) n ρ →
  let c := fun h : ℕ => let N : ℝ := h + nv P + 13; N * (err P n + ρ) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000
  let b := fun q d h : ℕ => let W := Core.work q d (h + nv P + 1); W * ρ + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → (opsTwo P).cheats (ideal P) D E p ≤ c h) ∧
  (opsTwo P).QSound (ideal P) D b ∧
  ∀ (St W K : Type) (U : Outer P.R St W K) F once t (G : Type) (RG : G → Type) (E : Env G RG) B, U.Dooms D →
    let x := ((opsTwo P).system F U once t).sound (Core.beside E (ideal P)) B
    (∀ h : ℕ, Law.Calls Sum.isRight B h → x ≤ c h) ∧
    ∀ a (q d h : ℕ), Tabled E a → Qrom.Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B → x ≤ b q d h) ∧
  (∀ (P : Params) (ε B : ℝ) (D : P.R.Doom ε), P.dm = 0 → P.nh = 0 → P.Sound → B ≤ 128.8 →
  Aes.Holds P.G (2 ^ P.c) (2 ^ B) (2 ^ (-140 : ℝ)) → 2 * P.thr * 2 ^ 64 ≤ card P.G.Chal →
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) p (h : ℕ), Law.Calls Sum.isLeft p h → let N : ℝ := h + nv P + 13
    (opsTwo P).cheats (ideal P) D E p ≤ 1.03 * N / 2 ^ 128 + 19 * N ^ 2 / 2 ^ 256) ∧
  (opsTwo P).QSound (ideal P) D fun q d h => let W := Core.work q d (h + nv P + 1)
    W / 2 ^ 139 + sharedBound W (1.00001 / 2 ^ 128) (2 ^ 256) 12) ∧
  (∀ (P : Params) (ε n β : ℝ) (D : P.R.Doom ε) (X G : Type) (RX : X → Type) (RG : G → Type)
  [∀ x, Fintype (RX x)] (A : Names P RX) ρ (E : Env G RG) p, P.dm = 0 → P.nh = 0 → P.Sound → Aes.Holds P.G (2 ^ P.c) n β → A.Ok →
  (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + nv P + A.n + 13
    A.cheatsTwo D ρ E p ≤ N * (err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
  ∀ a (q d h : ℕ), Tabled E a → Player a Sum.isLeft q d h p → let W := Core.work q d (h + nv P + A.n + 1)
    A.cheatsTwo D ρ E p ≤ W * β + sharedBound W (err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000) :=
  ⟨theoremB.1,
    theoremB.2.1,
    theoremB.2.2.1,
    theoremB.2.2.2,
    theoremBNamed,
    theoremBSplit,
    theoremBTwo.1,
    theoremBTwo.2.1,
    theoremBTwo.2.2⟩
end

section
open Classical Common Qrom Select Fintype
variable (P : Params)
/-- The verifier's calls, the share of a round, and all that is asked of a parameter set. -/
theorem terms_sound :
  (nv P =
  (∑ i, 2 ^ (P.G.n i + 1) * (2 * blocks P i + 4) + 4 * card P.G.E + 4 * (128 + P.tl + P.dm + 4 + P.nq) + P.nh + 16 : ℕ)) ∧
  (∀ (n : ℝ), err P n =
  ((1 + 1 / 2 ^ 19) *
  max (n ^ 3 / 6 / 2 ^ 512) (max (1 / 2 ^ 128) ((max 2 (P.dm + 1) : ℝ) / card P.G.Chal * (P.thr / 2 ^ 64))) : ℝ)) ∧
  (ideal P =
  (Core.beside (.random fun z => unif z.Ans) (Core.beside (Core.idealCipher Blk Blk) (Core.idealCipher Dg Blk)) : Env (Z P) (V P))) ∧
  (P.Ok → Function.Injective P.G.lift → P.R.Graded (P.dm + 1) → 2 ^ 32 ≤ P.thr → (Set.range P.quad).Finite →
    Real.logb 2 (Set.range P.quad).ncard ≤ 2 ^ 50 → P.Sound) ∧
  (P.G.τ ≤ 20 → (∀ i, P.G.n i < 22) → (∀ i, P.G.lead i) → P.dm + 4 ≤ 128 → P.c ≤ 256 → Function.Injective P.eno → (∀ e, P.eno e < 2 ^ 20) →
    Function.Injective P.sno → Function.Injective P.lane → 4 * (128 + P.tl + P.dm + 4 + P.nq) + P.nh ≤ 2 ^ 20 → P.Ok) :=
  ⟨rfl,
    by intros; rfl,
    rfl,
    fun a b c d e f => ⟨a, b, c, d, e, f⟩,
    fun a b c d e f g h i j => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩
end

section
open Classical Common Qrom Select Fintype
variable {X G : Type} {RX : X → Type} {RG : G → Type} {P : Params} (A : Names P RX)
/-- The verifiers and games where the hashes cover a name, and all that is asked of resolve. -/
theorem terms_names :
  (∀ (y : P.St × Proof A.ops), A.verify y =
  (do
  let ok ← Core.left (A.ops.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1)) :
    Prog (Z P ⊕ X) (Two (V P) RX) Bool)) ∧
  (∀ {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG)
    (P.St × Proof A.ops)), A.cheats D ρ E p =
  (Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verify y)) fun y => D.False y.1 () () :
    ℝ)) ∧
  (∀ (y : P.St × Proof A.opsTwo), A.verifyTwo y =
  (do
  let ok ← Core.left (A.opsTwo.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1)) :
    Prog (Z P ⊕ X) (Two (V P) RX) Bool)) ∧
  (∀ {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG)
    (P.St × Proof A.opsTwo)), A.cheatsTwo D ρ E p =
  (Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verifyTwo y)) fun y => D.False y.1 () () :
    ℝ)) ∧
  ((∀ s, NoDraw (A.resolve s)) → (∀ s, Law.Calls Sum.isLeft (A.resolve s) A.n) → A.n ≤ 2 ^ 64 →
    (∀ s, Law.Calls (Sum.elim Sum.isLeft fun _ => false) (A.resolve s) 0) → A.Ok) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    fun a b c d => ⟨a, b, c, d⟩⟩
end

section
open Classical Common Qrom Select Fintype
variable {X G : Type} {RX : X → Type} {RG : G → Type} {P : Params} (A : Split P RX)
/-- The same where the salt covers less than the name. -/
theorem terms_split :
  (∀ (y : P.St × Proof A.ops), A.verify y =
  (do
  let ok ← Core.left (A.ops.verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1)) :
    Prog (Z P ⊕ X) (Two (V P) RX) Bool)) ∧
  (∀ {ε : ℝ} (D : P.R.Doom ε) (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (p : Prog ((Z P ⊕ X) ⊕ G) (Two (Two (V P) RX) RG)
    (P.St × Proof A.ops)), A.cheats D ρ E p =
  (Vole.cheats (Core.beside (Core.beside (ideal P) (.random ρ)) E) p (fun y => Core.left (A.verify y)) fun y => D.False y.1 () () :
    ℝ)) ∧
  (A.toNames.Ok → (∀ s, A.join (A.strip (A.name s)) (P.shown (A.name s)) = A.name s) → A.Ok) ∧
  (A.ops = { A.toNames.ops with salt := fun s => (Cipher.ops P).salt (A.strip (A.name s)) }) :=
  ⟨by intros; rfl,
    by intros; rfl,
    fun a b => ⟨a, b⟩,
    rfl⟩
end
end Vrf.Vole.Cipher
