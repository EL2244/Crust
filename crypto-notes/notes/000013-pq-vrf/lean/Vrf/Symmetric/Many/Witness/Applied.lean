import Vrf.Symmetric.Many.Main
import Vrf.Symmetric.Secret.Proof.Small
import Vrf.Symmetric.Secret.Witness.Bridges
/-! # The figure of the crate for two users, with numbers -/
noncomputable section
namespace Vrf.Symmetric.Many
open Classical Vrf.Core Vole Fintype AsconVrf Vrf.Ascon
open Common hiding right Block PK

/-- At ν = 4, for two users and at most 2^64 queries and proofs, the error is 2^-42, and the reduction keeps its counts.
A tester with one call of each kind is a case. -/
def FigureApplied : Prop := ∀ (In : Type) [Finite In] (u : Setting) [Finite u.Lane], u.Crate → u.Wired →
  let S := (crate In u).system ((crate In u).lasting 2 false true)
  let Small (A : S.Tester) := S.pseudorandom (beside (aesWorld In u) (.random fun _ => unif Cipher.Dg)) (fun _ => unif Cipher.Dg) A ≤
    1 / 2 ^ 42 + (aesFrame In _).keyed.listingAny 2 (aesWorld In u) (crateLister In 2 u 4 A)
  (∀ (A : S.Tester) (q n : ℕ), Spends A q n → q ≤ 2 ^ 64 → n ≤ 2 ^ 64 → Small A ∧
    ∀ l h pk, (∀ k, Law.Calls onChallenge (A k) l) → (∀ k, Law.Calls onOuter (A k) h) → let B := crateLister In 2 u 4 A pk
      Law.Calls onValue B (n + l) ∧ Law.Calls onGuess B (h + q + 1280) ∧
      Ends (·.length ≤ 8 * (q + 1280 + n * Cipher.nvHide (params In u))) B) ∧
  (Nonempty In → ∃ A : Caller expand _ _ _ _ 2 (aesSystem (params In u) Stmt.name 0),
    (∀ h v q n l g, A.Spends h v q n l g ↔ 0 < h ∧ 0 < v ∧ 0 < q ∧ 0 < n ∧ 0 < l ∧ 0 < g) ∧ Small A.real)
attribute [local irreducible] Law.Calls Ends Cipher.nvHide in
theorem figureApplied : FigureApplied := fun In _ u _ hc hw => by
  intro S Small
  have one (A : S.Tester) (q n : ℕ) (s : Spends A q n) (hq : q ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) : Small A :=
    ((Main.crateFigure In 2 u 4 0 hc hw (.inr ⟨rfl, rfl⟩) A q n s).1 hn (by norm_num)).trans (add_le_add_left
      ((add_le_add_right (by norm_num) _).trans (work_small (c := 3840) hq (by norm_num) hn (nvHide_le In u hc) (by norm_num))) _)
  refine ⟨fun A q n s hq hn => ⟨one A q n s hq hn, (Main.crateFigure In 2 u 4 0 hc hw (.inr ⟨rfl, rfl⟩) A q n s).2⟩, fun ⟨x⟩ => ?_⟩
  obtain ⟨A, a⟩ := (spent _ _ _ _ _ _ expand _ _ _ _ _ (aesSystem (params In u) Stmt.name 0) x (.inr (.inl (0, true, 0))) ⟨0⟩).1
  have s := (a 1 1 1 1 1 1).2 (by simp)
  exact ⟨A, a, one _ 1 1 ⟨fun k => calls_drawn _ (s.proof k), fun k => calls_drawn _ (s.request k)⟩ (by norm_num) (by norm_num)⟩
end Vrf.Symmetric.Many
