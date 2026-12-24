import SemiHonest.Vote.Task

/-!
# Scrambling a key

Alice regards the key as an element of a finite field, multiplies it by a random element other than zero, and splits the
product into two halves. All that matters about this is that it is a bijection, and that two different keys seldom get the same
first half.
-/

noncomputable section
namespace SemiHonest.Vote
open Classical

/-- A random way to split keys into two halves, so that the first half serves to check a key. -/
structure Scrambler (κ : ℕ) where
  Seed : Type
  [finite : Finite Seed]
  [nonempty : Nonempty Seed]
  card_seed : Nat.card Seed ≤ Nat.card (Key κ)
  split : Seed → Key κ ≃ Word κ × Word κ
  collision : ∀ z z', z' ≠ z → ((unif Seed).pr fun r => (split r z').1 = (split r z).1) ≤ 1 / 2 ^ κ

attribute [instance] Scrambler.finite Scrambler.nonempty

/-- Removing an outcome that lies in an event does not make the event more likely. -/
theorem pr_unif_ne_le {Ω : Type} [Finite Ω] [Nonempty Ω] {a : Ω} [Nonempty {ω // ω ≠ a}] {E : Ω → Prop} (h : E a) :
    (unif {ω // ω ≠ a}).pr (E ·.val) ≤ (unif Ω).pr E := by
  have product := (unif Ω).pr_mul_pr_cond (· ≠ a) (¬E ·)
  rw [unif_cond_eq_law, pr_law, Law.pr_congr _ (E := fun ω => ω ≠ a ∧ ¬E ω) (F := (¬E ·)) (by grind),
    Law.pr_not _ E, Law.pr_not _ fun ω : {ω // ω ≠ a} => E ω.val] at product
  nlinarith [(unif Ω).pr_le_one (· ≠ a), (unif {ω // ω ≠ a}).pr_le_one (E ·.val)]

/-- Multiplication in a field `K` whose elements are the keys and whose additive group is a product of two halves. -/
def Scrambler.ofField {κ : ℕ} {K A : Type} [Field K] [Finite K] [AddCommGroup A] [Fintype A]
    (key : Key κ ≃ K) (halves : K ≃+ A × A) (bits : A ≃ Word κ) : Scrambler κ :=
  haveI : Nonempty {r : K // r ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let times (r : {r : K // r ≠ 0}) : K ≃ K := .mulLeft₀ r.val r.2
  { Seed := {r : K // r ≠ 0}
    card_seed := Nat.card_le_card_of_injective _ (key.symm.injective.comp Subtype.val_injective)
    split r := key.trans ((times r).trans (halves.toEquiv.trans (bits.prodCongr bits)))
    collision z z' ne := by
      have d_ne : key z' - key z ≠ 0 := sub_ne_zero.2 (key.injective.ne ne)
      calc _ ≤ (unif {r : K // r ≠ 0}).pr fun r => (halves ((key z' - key z) * r.val)).1 = 0 :=
            Law.pr_mono _ fun r same => by
              have : (halves (r.val * key z')).1 = (halves (r.val * key z)).1 := bits.injective same
              rw [mul_comm, mul_sub, map_sub]
              exact sub_eq_zero.2 this
        _ ≤ (unif K).pr fun r => (halves ((key z' - key z) * r)).1 = 0 :=
            pr_unif_ne_le (E := fun r => (halves ((key z' - key z) * r)).1 = 0) (by simp)
        _ = 1 / Fintype.card A := pr_eq_of_unif (law_fst_of_bijective ((times ⟨_, d_ne⟩).trans halves.toEquiv).bijective) 0
        _ = 1 / 2 ^ κ := by simp [Fintype.card_congr bits] }

theorem exists_scrambler (κ : ℕ) : Nonempty (Scrambler κ) := by
  obtain rfl | pos := κ.eq_zero_or_pos
  · exact ⟨⟨Unit, by simp, fun _ => Fintype.equivOfCardEq (by simp), fun _ _ _ => (Law.pr_le_one _ _).trans (by simp)⟩⟩
  have ne : 2 * κ ≠ 0 := by omega
  obtain ⟨key⟩ : Nonempty (Key κ ≃ GaloisField 2 (2 * κ)) := Finite.card_eq.1 (by simp [GaloisField.card 2 _ ne])
  have halves : GaloisField 2 (2 * κ) ≃ₗ[ZMod 2] (Fin κ → ZMod 2) × (Fin κ → ZMod 2) :=
    .ofFinrankEq _ _ (by rw [GaloisField.finrank 2 ne, Module.finrank_prod, Module.finrank_fin_fun, two_mul])
  exact ⟨.ofField key halves.toAddEquiv (Fintype.equivOfCardEq (by simp))⟩

end SemiHonest.Vote
