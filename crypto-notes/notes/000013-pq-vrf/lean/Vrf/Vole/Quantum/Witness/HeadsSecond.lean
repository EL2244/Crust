import Vrf.Vole.Quantum.Main
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole

section
open Classical Common Qrom Select Vole.Count Fintype
open Quantum (Tabled)
/-- Adaptive soundness, for any public-coin proof and for the hashed forms. -/
theorem heads_quantum :
  (∀ (Z G K α Y : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a
  (P : PublicCoin V α Y) (C : Select.Chain V K (J := 0) fun _ => Unit) [∀ k, Fintype (C.Cell k)] o m win (names : Y → Finset K) p
  (q d h n r r₀ : ℕ) (ε ε₀ : ℝ), 0 ≤ ε → 0 ≤ ε₀ → Tabled E a → C.Ok ν o ε → Planted ν m win ε₀ (r₀ * ε₀) →
  (∀ z, m z → ¬ o (C.cell z)) → (∀ y, (names y).card ≤ r) → let o' z := m z || o (C.cell z)
  Player a o' q d h p → P.Ok o' n → P.Forces ν (fun g y => win g y ∨ ∃ k ∈ names y, C.lucky g Fin.elim0 k) →
  P.cheats ν E p ≤ Core.work q d (h + n + r + r₀) * max ε ε₀) ∧
  (∀ (Z G K α Y : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] ν (E : Env G RG) a
  (P : PublicCoin V α Y) (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (C : Select.Chain V K D)
  [∀ k, Fintype (C.Cell k)] o m win (script : Table V → Y → (Fin J → Z) × K) p (q d h n r₀ : ℕ) (ε ε₀ M : ℝ),
  0 ≤ ε → 0 ≤ ε₀ → 0 < M → (∀ i, M ≤ card (D i)) → Tabled E a → C.Ok ν o ε → Planted ν m win ε₀ (r₀ * ε₀) →
  (∀ z, m z → ¬ o (C.cell z)) → (∀ g g' y, (∀ z, m z → g' z = g z) → script g' y = script g y ∧ (win g' y ↔ win g y)) →
  let o' z := m z || o (C.cell z)
  Player a o' q d h p → P.Ok o' n → P.Forces ν (fun g y => win g y ∨ C.Hit g (script g y).1 (script g y).2) →
  P.cheats ν E p ≤ Core.work q d (h + n + r₀) * ε₀ +
    (if C.Apart then chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J) ∧
  (∀ (Z St W K : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) F
  (U : Outer R St W K) once t (ε : ℝ) (D : R.Doom ε) b (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, U.Dooms D →
  Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (∀ E₀, O.QSound E₀ D b → (O.system F U once t).sound (Core.beside E E₀) B ≤ b q d h) ∧
  ∀ ν, O.QSound (.random ν) D b → (O.system F U once t).sound (Nizk.rom E ν) B ≤ b q d h) ∧
  (∀ (F : Whole) (ε : ℝ) (D : F.R.Doom ε), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) →
  Both (S := F.S) F.z F.sa (wholeOps F.G F.z F.tree F.cap · F.sa F.co) D (card F.G.Chal) (leafErr F.S)) ∧
  (∀ (F : Whole) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.toForm.Ground b →
  b ≤ 128 → card F.Seed = 2 ^ 128 → card F.Com = 2 ^ 256 → F.R.Graded (F.dm + 1) →
  ∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128) ∧
  (∀ (F : Whole) (b g : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den →
  F.R.Graded (F.dm + 1) → let ε := max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (F.toForm.d / 2 ^ (b + g)))
  (∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h * max ε (leafErr F.S)) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → F.ops.QSound (.random Pt.law) D fun q d h =>
    work F.S F.R q d h * leafErr F.S + chainBound (work F.S F.R q d h) ε (2 ^ 256) (F.R.more + 4))) ∧
  (∀ (F : LeanForm) (ε : ℝ) (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  Both (S := F.S) F.z F.sa (leanOps F.G F.z · F.sa F.co) D (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) (1 / 2 ^ 134)) ∧
  (∀ (F : LeanForm) (ε : ℝ) (D : F.R.Doom ε), Function.Injective F.G.lift → F.R.Graded (F.dm + 1) →
  Both (S := F.S) F.z F.sa (leanOps F.G F.z · F.sa F.co) D (card F.G.Chal) (leafErr F.S)) ∧
  (∀ (F : LeanForm) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), F.toForm.Page b → F.toForm.Ground b →
  card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ sets, F.Shaped y →
  (∀ e, (F.running e).QSound (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → F.ops.QSound (.random Pt.law) D fun q d h =>
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) (F.R.more + 4))) ∧
  (∀ (F : LeanForm) (b : ℕ), F.toForm.Page b → F.toForm.Ground b → card F.Head = 128 → F.R.Graded (F.dm + 1) →
  F.R.Flat → F.R.Boolean → (F.z.binds ∨ F.sa.Room (2 ^ 256)) → ∀ y ∈ sets, F.Shaped y →
  ∀ m (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (F.system (Outer.fixed (S := F.S) F.R m)).sound (Nizk.rom E Pt.law) B ≤
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) 4) ∧
  (∀ {S : Shape} {R : Rel S.K S.Wit S.Pad} (z : Sizes) {X : Space (S := S)} (sa : Salting R.St X.Sent X.Salt)
    (O : X.Chain R → Ops R (Pt R X) Pt.Ans) {ε : ℝ} (D : R.Doom ε) (n ε₀ : ℝ), Both z sa O D n ε₀ ↔
  ((∀ e, (O (running R X e)).QSound (.random Pt.law) D fun q d h => work S R q d h * max (roundErr S z n ε) ε₀) ∧
  ∀ M : ℝ, 0 < M → (X.binds ∨ sa.Room M) → M ≤ card X.D → (O (digests R X)).QSound (.random Pt.law) D fun q d h =>
    work S R q d h * ε₀ + chainBound (work S R q d h) (roundErr S z n ε) M (R.more + 4))) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (q d h : ℕ), work S R q d h =
  (Core.work q d (h + 2 * nv S R) : ℝ)) ∧
  (∀ (S : Shape), leafErr S =
  (card S.Seed / (2 * card S.Com) : ℝ)) :=
  ⟨adaptive.1,
    adaptive.2,
    pinnedValue.2,
    wholeQuantum.1,
    wholeQuantum.2,
    wholeQuantumBits,
    leanQuantum.1,
    leanQuantum.2.1,
    leanQuantum.2.2,
    leanSystemAt,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
/-- The same for each ending. -/
theorem heads_endQuantum :
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)),
  (∀ e, (Ending.plain).running R e = running R X e) ∧ (Ending.plain).chain R = digests R X ∧
  ∀ (μ : Ending X) Z V (O : Ops R Z V) E₀ ε (D : R.Doom ε) b, ¬ μ matches .one .. → (μ.QSound O E₀ D b ↔ O.QSound E₀ D b)) ∧
  (∀ (Z St W K : Type) (V : Z → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S)) (μ : Ending X)
  (O : Ops R Z V) F (U : Outer R St W K) once t (ε : ℝ) (D : R.Doom ε) b (G : Type) (RG : G → Type) (E : Env G RG) a B q d h, U.Dooms D →
  Tabled E a → Counted (Sum.elim a Qrom.all) Sum.isRight 1 q d h B →
  (∀ E₀, μ.QSound O E₀ D b → (μ.system O F U once t).sound (Core.beside E E₀) B ≤ b q d h) ∧
  ∀ ν, μ.QSound O (.random ν) D b → (μ.system O F U once t).sound (Nizk.rom E ν) B ≤ b q d h) ∧
  (∀ (F : Whole) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → μ.Both (S := F.S) D F.z F.sa (wholeOps F.G F.z F.tree F.cap · F.sa F.co) (card F.G.Chal) (leafErr F.S)) ∧
  (∀ (F : Whole) (μ : Ending F.X) (b g : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), μ.Ok (S := F.S) F.R →
  F.toForm.Page b → F.z.num * 2 ^ g ≤ F.z.den → F.R.Graded (F.dm + 1) →
  let ε := max ((2 : ℝ) ^ (3 * b - 512 : ℤ) / 6) (max ((2 : ℝ) ^ (-128 : ℤ)) (F.toForm.d / 2 ^ (b + g)))
  (∀ e, μ.QSound (S := F.S) (F.runsAt μ e) (.random Pt.law) D fun q d h => work F.S F.R q d h * max ε (leafErr F.S)) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → μ.QSound (S := F.S) (F.opsAt μ) (.random Pt.law) D fun q d h =>
    work F.S F.R q d h * leafErr F.S + chainBound (work F.S F.R q d h) ε (2 ^ 256) (F.R.more + 4)) ∧
  ((b, g, F.toForm.d) ∈ refSets → card F.Seed = 2 ^ 128 → card F.Com = 2 ^ 256 → max ε (leafErr F.S) ≤ 2.25 / 2 ^ 128)) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε) (x : Fin F.G.τ → ℕ), μ.Ok (S := F.S) F.R →
  Function.Injective F.G.lift → F.R.Graded (F.dm + 1) → card F.Head = 128 → 2 ^ 136 ≤ card F.Com → F.G.τ ≤ 32 → (∀ i, F.G.n i < 64) →
  (∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) →
  μ.Both (S := F.S) D F.z F.sa (leanOps F.G F.z · F.sa F.co) (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) (1 / 2 ^ 134)) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (ε : ℝ) (D : F.R.Doom ε), μ.Ok (S := F.S) F.R → Function.Injective F.G.lift →
  F.R.Graded (F.dm + 1) → μ.Both (S := F.S) D F.z F.sa (leanOps F.G F.z · F.sa F.co) (card F.G.Chal) (leafErr F.S)) ∧
  (∀ (F : LeanForm) (μ : Ending F.X) (b : ℕ) (D : F.R.Doom (2 ^ (-128 : ℤ))), μ.Ok (S := F.S) F.R →
  F.toForm.Page b → F.toForm.Ground b → card F.Head = 128 → F.R.Graded (F.dm + 1) → ∀ y ∈ sets, F.Shaped y →
  (∀ e, μ.QSound (S := F.S) (F.runsAt μ e) (.random Pt.law) D fun q d h => work F.S F.R q d h / 2 ^ 128) ∧
  ((F.z.binds ∨ F.sa.Room (2 ^ 256)) → μ.QSound (S := F.S) (F.opsAt μ) (.random Pt.law) D fun q d h =>
    work F.S F.R q d h / 2 ^ 134 + chainBound (work F.S F.R q d h) (1 / 2 ^ 128) (2 ^ 256) (F.R.more + 4))) ∧
  (∀ (F : LeanForm) (b : ℕ), 64 ≤ b → card F.G.Chal = 2 ^ b → F.z.den = 2 ^ (64 + b) →
  F.z.num = 2 ^ (b - 64) / F.toForm.d * 2 ^ b → F.toForm.Ground b ∧ Nonempty (Fin F.z.num ≃ Fin (2 ^ (b - 64) / F.toForm.d) × F.G.Chal)) :=
  ⟨endGames.1,
    endGames.2.1,
    wholeEndQuantum.1,
    wholeEndQuantum.2,
    leanEndQuantum.1,
    leanEndQuantum.2.1,
    leanEndQuantum.2.2.1,
    leanEndQuantum.2.2.2⟩
end

section
open Classical Common Qrom Select Vole.Count Fintype
open Quantum (Tabled)
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} (μ : Ending X) {Z G : Type} {V : Z → Type} {RG : G → Type}
  (O : Ops R Z V) (E₀ : Env Z V) {ε : ℝ} (D : R.Doom ε)
/-- The games and their bounds. -/
theorem terms_games :
  (∀ (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) (R.St × Proof O)), O.cheats E₀ D E p =
  (Vole.cheats (Core.beside E₀ E) p (fun x => Core.left (O.verify x.1 x.2)) fun x => D.False x.1 x.2.later.m0 x.2.later.m1 : ℝ)) ∧
  (∀ (b : (q d h : ℕ) → ℝ), O.QSound E₀ D b ↔
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) a p q d h,
  Tabled E a → Player a Qrom.all q d h p → O.cheats E₀ D E p ≤ b q d h)) ∧
  (∀ (b : (q d h : ℕ) → ℝ), μ.QSound O E₀ D b ↔
  (∀ (G : Type) (RG : G → Type) (E : Env G RG) a p q d h,
  Tabled E a → Player a Qrom.all q d h p → Vole.cheats (Core.beside E₀ E) p (fun x : R.St × Proof O => Core.left (μ.verify O x.1 x.2))
    (fun x => D.False x.1 x.2.later.m0 x.2.later.m1) ≤ b q d h)) ∧
  (∀ (z : Sizes) (sa : Salting R.St X.Sent X.Salt) (O : X.Chain R → Ops R (Pt R X) Pt.Ans) (n ε₀ : ℝ), μ.Both D z sa O n ε₀ ↔
  ((∀ e, μ.QSound (O (μ.running R e)) (.random Pt.law) D fun q d h => work S R q d h * max (roundErr S z n ε) ε₀) ∧
  ∀ M : ℝ, 0 < M → (X.binds ∨ sa.Room M) → M ≤ card X.D → μ.QSound (O (μ.chain R)) (.random Pt.law) D fun q d h =>
    work S R q d h * ε₀ + chainBound (work S R q d h) (roundErr S z n ε) M (R.more + 4))) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Qrom Select Symmetric.Keys Fintype
open Quantum (Tabled)
/-- Leaves from an ideal primitive, and a pinned value. -/
theorem heads_ideal :
  (∀ (U Z Z' G K Cm α Y : Type) (V : Z → Type) (V' : Z' → Type) (RG : G → Type) [∀ z, Fintype (V z)]
  μ (t : U → Table V') ν (E : Env G RG) a (P : PublicCoin (Two V' V) α Y) (cell : Z → K) (lucky : U → Table V → K → Prop)
  [∀ k, Fintype {z // cell z = k}] o (amb : U → Cm → Prop) (named : Y → Finset Cm) (names : Y → Finset K) p (q d h n r r₀ m : ℕ) (ε ε₀ : ℝ),
  let C u : Select.Chain V K (J := 0) fun _ => Unit := ⟨cell, nofun, nofun, nofun, nofun, fun g _ => lucky u g⟩
  let o' := Sum.elim Qrom.all (o ∘ cell)
  0 ≤ ε → 0 ≤ ε₀ → Tabled E a → (∀ u, (C u).Ok ν o ε) → (∀ Ω τ, Even (Ω := Ω) μ t τ (fun u _ => amb u) r₀ ε₀) →
  (∀ y, (named y).card ≤ m) → (∀ y, (names y).card ≤ r) → Player a o' q d h p → P.Ok o' n →
  P.ForcesIdeal t ν (fun u g y => (∃ c ∈ named y, amb u c) ∨ ∃ k ∈ names y, lucky u g k) →
  P.cheatsIdeal μ t ν E p ≤ Core.work q d (h + n + r + r₀ * m) * max ε ε₀) ∧
  (∀ (U Z Z' G K Cm α Y : Type) (V : Z → Type) (V' : Z' → Type) (RG : G → Type) [∀ z, Fintype (V z)]
  μ (t : U → Table V') ν (E : Env G RG) a (P : PublicCoin (Two V' V) α Y) (J : ℕ) (D : Fin J → Type) [∀ i, Fintype (D i)]
  [∀ i, Nonempty (D i)] (C : U → Select.Chain V K D) [∀ u k, Fintype ((C u).Cell k)] o o₁ (k : Z → Bool) (amb : U → Cm → Prop)
  (named : Y → Finset Cm) (script : U → Table V → Y → (Fin J → Z) × K) p (q d h n r₀ m : ℕ) (ε ε₀ M : ℝ), let o' := Sum.elim Qrom.all o₁
  0 ≤ ε → 0 ≤ ε₀ → 0 < M → (∀ i, M ≤ card (D i)) → Tabled E a → (∀ u, (C u).Ok ν o ε ∧ o ∘ (C u).cell = o₁) →
  {z | k z}.Finite → (∀ z, k z → ¬ o₁ z) → (∀ u g g' y, (∀ z, k z → g' z = g z) → script u g' y = script u g y) →
  (∀ Ω τ, Even (Ω := Ω) μ t τ (fun u _ => amb u) r₀ ε₀) → (∀ y, (named y).card ≤ m) → Player a o' q d h p → P.Ok o' n →
  P.ForcesIdeal t ν (fun u g y => (∃ c ∈ named y, amb u c) ∨ (C u).Hit g (script u g y).1 (script u g y).2) →
  P.cheatsIdeal μ t ν E p ≤ Core.work q d (h + n + r₀ * m) * ε₀ +
    (if ∀ u, (C u).Apart then chainBound else sharedBound) (Core.work q d (h + n + 1)) ε M J) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes) (N NO Tops A κ B : Type) [Fintype NO] [Nonempty NO]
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
    W q d h * (r / card B) + chainBound (W q d h) (roundErr S z (card S.Chal) ε) M (R.more + 4)) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes) (N NO Tops A κ B : Type) [Fintype NO] [Nonempty NO]
  [Fintype Tops] [Nonempty Tops] [Fintype κ] [Fintype B] [Nonempty B] (T : Trees S (fun _ : κ × Bool × B => B) z.Salt) (e : Tops ≃ T.Tops)
  leaf sa co (μ : Ending (z.space S N NO Tops)) (ε : ℝ) (D : R.Doom ε) (key : A × S.Seed ↪ κ) (part : z.Salt × (Σ i, Idx (S.n i)) → A)
  (b b' : z.Salt × (Σ i, Idx (S.n i)) → B) (cut : S.Com ↪ B × B) (r n : ℕ), μ.Ok R → Function.Injective S.lift → R.Graded (S.dm + 1) →
  card S.Seed ≤ card B → card (z.Salt × (Σ i, Idx (S.n i))) ≤ card B ^ 2 → (∀ x, b x ≠ b' x) → 1 ≤ r →
  (∀ a y, {x | part x = a ∧ (b x = y ∨ b' x = y)}.ncard ≤ r) →
  (∀ E σ i j s, let x := (σ, ⟨i, j⟩); cut (val (cipher E) (leaf σ i j s)).1 = (E (key (part x, s)) (b x), E (key (part x, s)) (b' x))) →
  let O C := ciphered (X := z.space S N NO Tops) T e leaf C sa co
  let E₀ := Core.beside (Core.idealCipher κ B) (.random (Pt.law (R := R) (X := z.space S N NO Tops)))
  let W (q d h : ℕ) := Core.work q d (h + n + nv S R)
  (∀ C s π, C = μ.chain R ∨ (∃ c, C = μ.running R c) → NoDraw (μ.verify (O C) s π) ∧ Law.Calls Qrom.all (μ.verify (O C) s π) n) →
  (∀ c, μ.QSound (O (μ.running R c)) E₀ D fun q d h => W q d h * max (roundErr S z (card S.Chal) ε) (r / card B)) ∧
  ∀ M : ℝ, 0 < M → (z.binds ∨ sa.Room M) → M ≤ card z.D → μ.QSound (O (μ.chain R)) E₀ D fun q d h =>
    W q d h * (r / card B) + chainBound (W q d h) (roundErr S z (card S.Chal) ε) M (R.more + 4)) ∧
  (∀ (Q X Key : Type) (R : Q → Type) (S : Core.Verifier Q R) (P : Pin S X Key) [Inhabited X],
  (∀ [Fintype Key], ∃ plain, P.Fits ⟨P.star, plain⟩ P.twice) ∧ ∀ A,
  (∀ E T two, P.Ok → P.Fits T two → Math.Steady E → S.wrong E T A ≤ cheats E (P.liar A) P.check P.untrue + ambiguous two E A) ∧
    ∀ a o j q d h n n₁ n₂, Counted a o j q d h (A ()) → Core.Short n A → (∀ c, Law.Calls o (P.parse c) n₁) →
      (∀ x, Law.Calls o (P.check x) n₂) → Counted a o j q d (h + n * (n₁ + n₂)) (P.liar A)) ∧
  (∀ (Z G Key : Type) (V : Z → Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (O : Ops R Z V) E₀ (ε : ℝ)
  (D : R.Doom ε) b (E : Env G RG) a (U : Core.Verifier (Z ⊕ G) (Two V RG)) (P : Pin U (R.St × Proof O) Key) [Inhabited (R.St × Proof O)]
  T two A (q d h n n₁ n₂ : ℕ), O.QSound E₀ D b → Quantum.Tabled E a → Math.Steady (Core.beside E₀ E) → P.Ok → P.Fits T two →
  (∀ x, P.check x = Core.left (O.verify x.1 x.2)) → (∀ x, P.untrue x → D.False x.1 x.2.later.m0 x.2.later.m1) →
  Select.Player a Qrom.all q d h (A ()) → Core.Short n A → (∀ c, Law.Calls Sum.isLeft (P.parse c) n₁) →
  (∀ s π, Law.Calls Qrom.all (O.verify s π) n₂) →
  U.wrong (Core.beside E₀ E) T A ≤ b q d (h + n * (n₁ + n₂)) + ambiguous two (Core.beside E₀ E) A) ∧
  (∀ (Z G Key : Type) (V : Z → Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S))
  (μ : Ending X) (O : Ops R Z V) E₀ (ε : ℝ) (D : R.Doom ε) b (E : Env G RG) a (U : Core.Verifier (Z ⊕ G) (Two V RG))
  (P : Pin U (R.St × Proof O) Key) [Inhabited (R.St × Proof O)] T two A (q d h n n₁ n₂ : ℕ), μ.QSound O E₀ D b → Quantum.Tabled E a →
  Math.Steady (Core.beside E₀ E) → P.Ok → P.Fits T two → (∀ x, P.check x = Core.left (μ.verify O x.1 x.2)) →
  (∀ x, P.untrue x → D.False x.1 x.2.later.m0 x.2.later.m1) → Player a Qrom.all q d h (A ()) → Core.Short n A →
  (∀ c, Law.Calls Sum.isLeft (P.parse c) n₁) → (∀ s π, Law.Calls Qrom.all (μ.verify O s π) n₂) →
  U.wrong (Core.beside E₀ E) T A ≤ b q d (h + n * (n₁ + n₂)) + ambiguous two (Core.beside E₀ E) A) :=
  ⟨adaptiveIdeal.1,
    adaptiveIdeal.2,
    cipherLeaves,
    cipherEndLeaves,
    pinnedValue.1,
    pinnedSound,
    endGames.2.2⟩
end

section
open Classical Common Qrom Select Symmetric.Keys Fintype
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {S : Shape} {R : Rel S.K S.Wit S.Pad} {Salt F : Type} (f : (z : Z) →
  Prog Z' V' (V z))
  {X : Space (S := S)} [∀ z, Nonempty (V' z)] (T : Trees S V' X.Salt) (e : X.Tops ≃ T.Tops)
  (leaf : X.Salt → (i : Fin S.τ) → Idx (S.n i) → S.Seed → Prog Z' V' (S.Tape i))
/-- The form with leaves from a cipher passes each call on, and changes nothing else. -/
theorem terms_ciphered :
  (∀ (T : Trees S V Salt), T.via f =
  (
  { T with grow := fun σ a δ => (T.grow σ a δ).via f, reveal := fun σ a δ c => (T.reveal σ a δ c).via f,
           regrow := fun σ c o => (T.regrow σ c o).via f } : Trees S V' Salt)) ∧
  (∀ (C : Chain R V Salt F), C.via f =
  (⟨C.D, C.counters, fun s σ x m => (C.first s σ x m).via f, fun h => (C.one h).via f, fun h α β m => (C.second h α β m).via f,
    fun k h => (C.ask k h).via f, fun k h m => (C.next k h m).via f, fun h => (C.chi h).via f, fun h a b => (C.third h a b).via f,
    fun h i => (C.last h i).via f⟩ : Chain R V' Salt F)) ∧
  (∀ (C : X.Chain R) (sa : Salting R.St X.Sent X.Salt) (co : Coins X.Key X.Sent), ciphered T e leaf C sa co =
  (
  let O := hashed (T.via fun _ => pure (Classical.arbitrary _)) e C sa co
  { Salt := X.Salt, Sent := X.Sent, T := T.via fun z => call (R := Two V' Pt.Ans) (.inl z),
    C := C.via fun z => call (R := Two V' Pt.Ans) (.inr z), nonce := Core.right O.nonce, salt := fun s r => Core.right (O.salt s r),
    coins := fun s σ w => Core.right (O.coins s σ w), leaf := fun σ i j s => Core.left (leaf σ i j s),
    hash := fun σ c x l => Core.right (O.hash σ c x l) } : Ops R (Z' ⊕ Pt R X) (Two V' Pt.Ans))) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Qrom
variable {Q X Key : Type} {R : Q → Type} {S : Core.Verifier Q R} (P : Pin S X Key)
/-- A pinned value: the premises, the true value, the reduction and the ambiguous keys, on any oracles. -/
theorem terms_pinned :
  (P.Ok ↔
  (∀ g c, let y := val g (P.parse c); NoDraw (S.verify c.1 c.2.1 c.2.2) ∧
  (∀ v, val g (S.verify c.1 c.2.1 c.2.2) = some v → v = y.2 ∧ val g (P.check y.1) = true) ∧
  (¬ P.untrue y.1 → ∃ s, val g (P.opens c.1 s) ∧ val g (P.value s c.1 c.2.1) = y.2))) ∧
  (∀ [Fintype Key] (k : S.PK) (x : S.In), P.star k x =
  (do
  let b ← all (P.opens k); let v ← all fun s => P.value s k x
  pure (if h : ∃! s, b s then some (v h.choose) else none) : Prog Q R (Option S.Out))) ∧
  (∀ [Fintype Key] (k : S.PK), P.twice k =
  ((fun b => ∃ s s', s ≠ s' ∧ b s ∧ b s') <$> all (P.opens k) : Prog Q R Prop)) ∧
  (∀ (T : S.Truth) (two : S.PK → Prog Q R Prop), P.Fits T two ↔
  (∀ g k, NoDraw (two k) ∧
  (∀ x s, (∀ s', val g (P.opens k s') ↔ s' = s) → val g (T.at' k x) = some (val g (P.value s k x))) ∧
  ∀ s s', s ≠ s' → val g (P.opens k s) → val g (P.opens k s') → val g (two k))) ∧
  (∀ [Inhabited X] (A : Unit → Prog Q R (List S.Claim)), P.liar A =
  (do
  (← A ()).foldr (fun c w => do
    let y ← P.parse c; if (← P.check y.1) = true ∧ P.untrue y.1 then pure y.1 else w) (pure default) : Prog Q R X)) ∧
  (∀ (two : S.PK → Prog Q R Prop) (E : Env Q R) (A : Unit → Prog Q R (List S.Claim)), ambiguous two E A =
  (E.Pr do Core.anyOf (← A ()) fun c => two c.1 : ℝ)) :=
  ⟨.rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end

section
open Classical Common Qrom Select Vole.Count Symmetric.Keys Fintype
variable {U Z Z' G Y α β : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type}
/-- A public-coin proof: its premises and its game. -/
theorem terms_coin :
  (∀ (g g' : Table V) (p : Prog Z V β), Seen g g' p ↔
  (∀ z ∈ (val g (logged p)).2, g' z = g z)) ∧
  (∀ (P : PublicCoin V α Y) (ν : (z : Z) → PMF (V z)) (E : Table V → Y → Prop), P.Forces ν E ↔
  (∀ g x, Qrom.Fits ν g → val g (P.verify x) = true → P.untrue x → E g (P.view g x))) ∧
  (∀ (P : PublicCoin V α Y) (ν : (z : Z) → PMF (V z)) (E : Env G RG) (p : Prog (Z ⊕ G) (Two V RG) α), P.cheats ν E p =
  (Vole.cheats (Core.beside (.random ν) E) p (fun x => Core.left (P.verify x)) P.untrue : ℝ)) ∧
  (∀ (ν : (z : Z) → PMF (V z)) (m : Z → Bool) (win : Table V → Y → Prop) (ε ε' : ℝ), Planted ν m win ε ε' ↔
  ({z | m z}.Finite ∧ ∀ (Ω : Type) (τ : PMF Ω) (tab : Ω → Table V) put o, Fresh τ tab put ν o → (∀ z, m z → o z) →
    ∃ P : Planting Ω Y, Serves P τ tab (fun w y => win (tab w) y) m ε ε')) ∧
  (∀ (P : PublicCoin V α Y) o n, (∀ x, NoDraw (P.verify x)) → (∀ x, Law.Calls o (P.verify x) n) →
    (∀ g g' x, val g (P.verify x) = true → Seen g g' (P.verify x) → P.view g' x = P.view g x) → P.Ok o n) :=
  ⟨by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl,
    fun _ _ _ a b c => ⟨a, b, c⟩⟩
end

section
open Classical Common Qrom Select Symmetric.Keys Fintype
variable {U Z Z' G Y α : Type} {V : Z → Type} {V' : Z' → Type} {RG : G → Type} (P : PublicCoin (Two V' V) α Y)
  (μ : PMF U) (t : U → Table V') (ν : (z : Z) → PMF (V z))
/-- The same beside an ideal primitive. -/
theorem terms_coinIdeal :
  (∀ (E : Env G RG) (p : Prog ((Z' ⊕ Z) ⊕ G) (Two (Two V' V) RG) α), P.cheatsIdeal μ t ν E p =
  (Vole.cheats (Core.beside (Core.beside (Core.table μ t) (.random ν)) E) p (fun x => Core.left (P.verify x)) P.untrue : ℝ)) ∧
  (∀ (E : U → Table V → Y → Prop), P.ForcesIdeal t ν E ↔
  (∀ u g x, Qrom.Fits ν g →
  val (tabs t id (u, g)) (P.verify x) = true → P.untrue x → E u g (P.view (tabs t id (u, g)) x))) :=
  ⟨by intros; rfl,
    by intros; rfl⟩
end
end Vrf.Vole
