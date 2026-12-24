import PolyMultipliers.LevelSumchecks
import PrefixRowColumnFolds
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace ShortAgreementSets
variable {K F Pos Y St Wit Msg : Type} [Field K] [Field F] [Algebra K F] [Algebra (ZMod 2) K] [Fintype K] [Fintype F] [CharP F 2]
  [Fintype Pos] {Dom : Finset K} (Λ : Level K F Pos Dom) {n₁ : ℕ} (e : Fin Λ.w × Unit ≃ (Fin n₁ → Bool) × Fin 3) (v : Basis (Fin 3) K F)
noncomputable def lin {n : ℕ} (c : F × ((Fin n → Bool) → F)) (o : (Y × (Fin n₁ → Msg × F)) × (Fin Λ.l → Msg × F)) : Linear F Λ.w Λ.l n :=
  ⟨fun i => v (e (i, ())).2 * eq2 o.1.2 (e (i, ())).1, fun j => (o.2 j).2, c.1, c.2⟩
theorem closed_small {past : Proto St} {pre : St → Proto Y} {ε : ℝ≥0} (c : St → _ → F × ((Fin 5 → Bool) → F)) {ext} {Rel : St → Wit → Prop}
    (hc : (Λ.inClear past (fun a => pi0 Λ Msg n₁ (pre a) ε ε) (fun a o => (lin Λ e v (c a o) o).claim) ext).Knowledge Rel) (Off A pr)
    (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = 34816) (hm : ∀ q, #(Λ.str q) = 2048) (h : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 24, 3, 25, 37, 17)) :
    (concreteLevel' Λ past (fun a => pi0 Λ Msg n₁ (pre a) (ε + (325 : ℕ) / Fintype.card F) (ε + (2 ^ 52 : ℕ) / Fintype.card F))
      (fun a o => (lin Λ e v (c a o) o).claim) ext Off (1 / 2 ^ 137) (1 / 2 ^ 148) (1 / 2 ^ 118)
      (fun a p => p.final 5 (lin Λ e v (c a p.o) p.o)) A pr 326).Knowledge Rel :=
  folds_small_shape Λ e v (err := fun a o => (lin Λ e v (c a o) o).claim.err) hc
    (fun a p => Level.final_of p (lin Λ e v (c a p.o) p.o) h (by decide)) Off A pr hK hn hm h
theorem closed_large {past : Proto St} {pre : St → Proto Y} {ε : ℝ≥0} (c : St → _ → F × ((Fin 6 → Bool) → F)) {ext} {Rel : St → Wit → Prop}
    (hc : (Λ.inClear past (fun a => pi0 Λ Msg n₁ (pre a) ε ε) (fun a o => (lin Λ e v (c a o) o).claim) ext).Knowledge Rel) (Off A pr)
    (hK : Fintype.card K = 2 ^ 64) (hn : #Dom = 131072) (hm : ∀ q, #(Λ.str q) = 8192) (h : (Λ.b, Λ.w, Λ.l, Λ.H, Λ.r, Λ.t) = (64, 48, 4, 28, 92, 16)) :
    (concreteLevel' Λ past (fun a => pi0 Λ Msg n₁ (pre a) (ε + (766 : ℕ) / Fintype.card F) (ε + (2 ^ 51 : ℕ) / Fintype.card F))
      (fun a o => (lin Λ e v (c a o) o).claim) ext Off (1 / 2 ^ 137) (1 / 2 ^ 141) (1 / 2 ^ 122)
      (fun a p => p.final 6 (lin Λ e v (c a p.o) p.o)) A pr 767).Knowledge Rel :=
  folds_large_shape Λ e v (err := fun a o => (lin Λ e v (c a o) o).claim.err) hc
    (fun a p => Level.final_of p (lin Λ e v (c a p.o) p.o) h (by decide)) Off A pr hK hn hm h
#print axioms closed_small
#print axioms closed_large
end ShortAgreementSets
