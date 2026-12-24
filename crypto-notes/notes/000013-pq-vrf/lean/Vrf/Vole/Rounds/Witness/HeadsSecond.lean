import Vrf.Vole.Rounds.Main
/-! # Pins: claims, and terms that they name, written out -/
noncomputable section
namespace Vrf.Vole

section
open Classical Common Gadget Shape Fintype
/-- The claims on lucky challenges. -/
theorem heads_rounds :
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (ε n : ℝ) (D : R.Doom ε) s m (P A : Set (Point S)) l φ a a0
  (z : Sizes), P.ncard ≤ n →
  let e₁ := portion fun y : R.Mat × R.Ch => R.LuckyLine s m P y.1
  let e₂ := portion (D.LuckyAsk s m A l)
  let e₃ := portion (R.LuckyChi s m A l)
  let e₄ := portion fun y : Fin z.den × S.Chal => y.1.val < z.num ∧ LuckyLast A φ a a0 y.2
  e₁ ≤ n ^ 3 / 6 / card S.K ^ S.ln ∧ e₂ ≤ max 0 ε ∧ e₃ ≤ 1 / card S.K ∧
  portion (LuckyLast A φ a a0) ≤ max 2 (S.dm + 1) / card S.Chal ∧ e₄ ≤ max 2 (S.dm + 1) / card S.Chal * (z.num / z.den) ∧
  max (max e₁ e₂) (max e₃ e₄) ≤ roundErr S z n ε) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z Salt F : Type) (V : Z → Type) (C : Chain R V Salt F) g s σ f q π,
  val g (C.replay s σ f q π) = C.h₃ g s σ f q π ∧
  (val g (C.accepts s σ f q π) = true ↔ π.c ≠ 0 ∧ val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c)) ∧
  (∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z Salt F : Type) (V : Z → Type) (C : Chain R V Salt F) g s σ f q π
  (ε : ℝ) (D : R.Doom ε) (P : Set (Point S)), Function.Injective S.lift → R.Graded (S.dm + 1) → (π.c, q) ∈ P → π.c ≠ 0 →
  let A := C.passed g s σ f q π P; let c := (C.c₁ g s σ f π).2
  (¬ C.Lucky g s σ f q π P D → (∃ u v, OnLine A u v ∧ u.1 = slope A) ∧ (∃ p ∈ A, ∃ p' ∈ A, p.1 ≠ p'.1) ∧
    (∀ k, R.quad s π.m0 k (slope A) = 0) ∧ (∀ k, R.high s π.m0 (C.stage g s σ f q π R.more).2 k (slope A) = 0) ∧
    ¬ D.Fails s π.m0 c π.m1 (slope A)) ∧
  (D.Fails s π.m0 c π.m1 (slope A) → C.Lucky g s σ f q π P D) ∧ (D.False s π.m0 π.m1 → C.Lucky g s σ f q π P D)) ∧
  (∀ (S : Shape) (e : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) (c c' : S.Chal) z z' u v,
  Function.Injective S.lift → let pt c z : Point S := (c, tags (corrected (rows e t c) fix c) z)
  OnLine {pt c z, pt c' z'} u v → (∀ k, u.1 (.inl k) ^ 2 = u.1 (.inl k)) →
  ∀ p, c p ≠ c' p → u.1 = up (groupString e t fix ⟨p.1.1, p.2⟩) fun a => u.1 (.inr a)) :=
  ⟨shares,
    replays,
    unlucky,
    slopeIsString⟩
/-- The share of the values with a property. -/
theorem terms_portion : ∀ {α : Type} [Fintype α] (E : α → Prop), portion E = (Nat.card {a // E a} / card α : ℝ) := by
  intros; rfl
end

section
open Classical Common Gadget Shape Fintype
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (C : Chain R V Salt F) (g : (z : Z) → V z)
  (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later) (P : Set (Point S))
/-- A run is lucky by one of the four sets, and by nothing else. -/
theorem terms_lucky :
  (∀ {ε : ℝ} (D : R.Doom ε), C.Lucky g s σ f q π P D ↔
  (
  let A := C.passed g s σ f q π P
  R.LuckyLine s π.m0 P (C.c₁ g s σ f π).1 ∨
  (∃ r < R.more, let y := C.stage g s σ f q π r; D.LuckyAsk s π.m0 A y.2 (val g (C.ask (R.more - 1 - r) y.1))) ∨
  R.LuckyChi s π.m0 A (C.stage g s σ f q π R.more).2 (C.χ g s σ f q π) ∨
  LuckyLast A (C.φ g s σ f q π) π.a (C.a₀ g s σ f q π) π.c)) ∧
  (C.passed g s σ f q π P =
  (R.passLine s π.m0 P (C.c₁ g s σ f π).1 π.α (C.β g s σ f q π) : Set (Point S))) ∧
  (∀ (A : Set (Point S)) (u v : S.Tags), OnLine A u v ↔
  (∀ p ∈ A,
  p.2.1 = S.lift p.1 • u.1 + v.1 ∧ ∀ k, p.2.2 (.inl k) = S.lift p.1 * u.2 (.inl k) + v.2 (.inl k))) ∧
  (∀ (A : Set (Point S)) (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (a : Fin S.dm → S.K) (a0 : S.K), passLast A φ a a0 =
  ({c | ∃ q, (c, q) ∈ A ∧ Rel.const φ a q (S.lift c) = a0} : Set S.Chal)) ∧
  (∀ (A : Set (Point S)) (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (a : Fin S.dm → S.K) (a0 : S.K) (c : S.Chal), LuckyLast A φ a a0 c ↔
  (c ∈ passLast A φ a a0 ∧ (passLast A φ a a0).ncard ≤ max 2 (S.dm + 1))) :=
  ⟨by intros; rfl,
    rfl,
    by intros; rfl,
    by intros; rfl,
    by intros; rfl⟩
end
end Vrf.Vole
