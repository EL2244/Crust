import Vrf.Qrom.Statement.Normal
import Common.Tools.Prog
/-! # Hashed schemes and tags are hashed systems -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q : Type} {R : Q → Type}
/-- Code that is written in another way changes no game. -/
theorem recoded (T : System Q R) {start act done peek} (h₁ : start = T.start) (h₂ : act = T.act) (h₃ : done = T.done) (h₄ : peek = T.peek)
    (E μ) : (∀ (M : T.Sim) keeps A, System.Sim.delta (S := { T with start, act, done, peek }) E { M with keeps } μ A = M.delta E μ A) ∧
      ∀ A, System.pseudorandom { T with start, act, done, peek } E μ A = T.pseudorandom E μ A := by
  subst h₁ h₂ h₃ h₄; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
theorem cases : Cases := fun Q Y R => by
  refine ⟨fun S U E μ => ?_, fun K X n k h e e' q => Prod.ext (h (congrArg Prod.fst q)) (congrArg Prod.snd q :)⟩
  have := recoded (hashed (S.system U) Y id named) (start := ((S.hashed Y).system U).start) (act := ((S.hashed Y).system U).act)
    (done := ((S.hashed Y).system U).done) (peek := ((S.hashed Y).system U).peek) (by simp only [left, via_map, via_each])
    (by funext k a s; cases a <;> simp only [left, via_map, via_pure]) (by funext a r; cases a <;> rfl) (by funext k p; exact p.elim) E μ
  exact ⟨fun M => this.1 M _, this.2⟩
theorem tagCases : TagCases := fun Q Y R T n asked E μ => by
  have := recoded (hashed (T.system n asked) Y id named) (start := ((T.hashed Y).system n asked).start)
    (act := ((T.hashed Y).system n asked).act) (done := ((T.hashed Y).system n asked).done) (peek := ((T.hashed Y).system n asked).peek)
    (by simp only [left, via_map, via_each]) (by
      funext k a s
      rcases a with _ | ⟨i, j, x, a⟩
      · simp only [left, via_map]
      · dsimp only; cases (s i).2.2[j]? <;> simp only [left, via_map, via_pure, Option.elim])
    (by funext a r; cases a <;> rfl) (by funext k p; exact p.elim) E μ
  exact ⟨fun M => this.1 M _, this.2⟩
end Vrf.Qrom.Normal
