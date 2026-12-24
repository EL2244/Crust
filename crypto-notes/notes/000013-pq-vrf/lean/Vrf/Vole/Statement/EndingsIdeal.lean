import Vrf.Vole.Statement.EndingsQuantum
import Vrf.Vole.Statement.QuantumIdeal
import Vrf.Vole.Statement.Pinned
/-! # Leaves from an ideal cipher, and a pinned value, for each ending -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Symmetric.Keys Fintype
/-- The claim CipherLeaves for the verifier and the chains of an ending. -/
def CipherEndLeaves : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (z : Sizes) (N NO Tops A κ B : Type) [Fintype NO] [Nonempty NO]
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
    W q d h * (r / card B) + chainBound (W q d h) (roundErr S z (card S.Chal) ε) M (R.more + 4)
/-- The claim PinnedBy for the verifier of an ending. -/
def EndPinnedBy : Prop := ∀ (Z G Key : Type) (V : Z → Type) (RG : G → Type) (S : Shape) (R : Rel S.K S.Wit S.Pad) (X : Space (S := S))
  (μ : Ending X) (O : Ops R Z V) E₀ (ε : ℝ) (D : R.Doom ε) b (E : Env G RG) a (U : Core.Verifier (Z ⊕ G) (Two V RG))
  (P : Pin U (R.St × Proof O) Key) [Inhabited (R.St × Proof O)] T two A (q d h n n₁ n₂ : ℕ), μ.QSound O E₀ D b → Quantum.Tabled E a →
  Math.Steady (Core.beside E₀ E) → P.Ok → P.Fits T two → (∀ x, P.check x = Core.left (μ.verify O x.1 x.2)) →
  (∀ x, P.untrue x → D.False x.1 x.2.later.m0 x.2.later.m1) → Player a Qrom.all q d h (A ()) → Core.Short n A →
  (∀ c, Law.Calls Sum.isLeft (P.parse c) n₁) → (∀ s π, Law.Calls Qrom.all (μ.verify O s π) n₂) →
  U.wrong (Core.beside E₀ E) T A ≤ b q d (h + n * (n₁ + n₂)) + ambiguous two (Core.beside E₀ E) A
end Vrf.Vole
