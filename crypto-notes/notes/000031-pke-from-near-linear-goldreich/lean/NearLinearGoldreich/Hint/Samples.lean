import NearLinearGoldreich.Parities.Chance
import NearLinearGoldreich.Shallow.Generator

/-! # The secrets are hard to find, even up to constants

A candidate for the secrets is tested on two further samples, by adding up its two errors. The mean sign of this sum is a
square, so no candidate counts against the test, and a candidate that is right up to constants has the mean b². The
paper tests on many samples and uses only a constant advantage; we have a tiny advantage to spare. -/
noncomputable section
namespace NearLinearGoldreich.Labels
open Finset Function Pke Recovery
open Pke.F2 (sign)

variable {m v K S : ℕ} {b ε : ℝ} {I Coin : Type} [Fintype I] [Finite Coin] [Nonempty Coin] {e : Coin → F2}

/-- One position in each secret. -/
abbrev Positions (v K : ℕ) : Type := Fin K → V v
/-- The sum of the secrets at these positions. -/
def sumAt (σ : Secrets v K) (π : Positions v K) : F2 := ∑ a, σ a (π a)
/-- Positions and their noisy parity. -/
def noisySample (e : Coin → F2) (σ : Secrets v K) (s : Positions v K × Coin) : Positions v K × F2 := (s.1, sumAt σ s.1 + e s.2)

/-- The problem Par, read as a list of independent samples. -/
theorem samples_pseudorandom (hard : ParitiesHard m v K (bias e) S ε) (few : Fintype.card I ≤ 2 ^ m) :
    Pseudorandom S ε fun (ω : Secrets v K × (I → Positions v K × Coin)) i => noisySample e ω.1 (ω.2 i) := by
  obtain ⟨α⟩ : Nonempty (I ↪ V m) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  have uniform (Z : Type) [Finite Z] [Nonempty Z] :
      (law fun (x : Wiring m v K × (V m → Z)) i => (fun a => x.1 a (α i), x.2 (α i))) = unif (I → Positions v K × Z) :=
    (law_comp (e := fun (x : Wiring m v K × (V m → Z)) β => (fun a => x.1 a β, x.2 β)) (law_bijective
      (bijective_iff_has_inverse.2 ⟨fun s => (fun a β => (s β).1 a, fun β => (s β).2), fun _ => rfl, fun _ => rfl⟩))
      fun s i => s (α i)).trans (law_restrict α.injective)
  have all := (hard Coin e (by rw [bias_eq]; ring)).map_proj (by fun_prop) (uniform F2)
  unfold Pseudorandom at all ⊢
  rw [law_left_comm] at all
  rw [← law_comp_snd (Ξ := Secrets v K) fun _ => uniform Coin]
  exact all

/-- The mean sign of a sum of two independent copies is a square. -/
theorem ex_two_copies {Z : Type} [Finite Z] [Nonempty Z] (φ : (I → Z) → Z → F2) :
    ((unif (I ⊕ Fin 2 → Z)).ex fun u => sign (∑ j, φ (fun i => u (.inl i)) (u (.inr j)))) =
      (unif (I → Z)).ex fun u => ((unif Z).ex fun z => sign (φ u z)) ^ 2 := by
  rw [← ex_of_law (e := fun p : (I → Z) × (Fin 2 → Z) => Sum.elim p.1 p.2)
    (law_bijective (Equiv.sumArrowEquivProdArrow ..).symm.bijective), ex_unif_pair]
  refine ex_congr _ fun u => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, F2.sign_sum]
  rw [ex_unif_prod fun (_ : Fin 2) z => sign (φ u z), Fin.prod_univ_two, sq]

/-- No small circuit finds all secrets up to constants, with probability above 2ε/b². -/
theorem secrets_hidden {s : ℕ} (hard : ParitiesHard m v K (bias e) S ε) (large : 4 ≤ m) (hv : v ≤ m) (hK : K ≤ 2 ^ m)
    (few : Fintype.card I + 2 ≤ 2 ^ m) {A : (I → Positions v K × F2) → Secrets v K} (hA : HasCirc A s) (size : s + (2 ^ m) ^ 9 ≤ S) :
    bias e ^ 2 * ((unif (Secrets v K × (I → Positions v K × Coin))).pr fun ω =>
      (A fun i => noisySample e ω.1 (ω.2 i)) = fun a x => ω.1 a x + ω.1 a 0) ≤ 2 * ε := by
  classical
  have sixteen : 16 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos large
  let error (u : I → Positions v K × F2) (s : Positions v K × F2) : F2 := s.2 + sumAt (A u) s.1
  let test (u : I ⊕ Fin 2 → Positions v K × F2) : F2 := ∑ j, error (fun i => u (.inl i)) (u (.inr j))
  have small : Recovery.Small m 9 fun x : (I ⊕ Fin 2 → Positions v K × F2) × Secrets v K => ∑ j, ((x.1 (.inr j)).2 + sumAt x.2 (x.1 (.inr j)).1) :=
    small_xor (a := 7) (by rw [Fintype.card_fin]; omega) fun j =>
      ((Small.proj (f := fun x : (I ⊕ Fin 2 → Positions v K × F2) × Secrets v K => (x.1 (.inr j)).2) (by fun_prop)).pair
        (small_parity (σ := fun x => x.2) (π := fun x => (x.1 (.inr j)).1) hv hK (by fun_prop) (by fun_prop))).table
        (fun p : F2 × F2 => p.1 + p.2) (by simp only [len_prod, len_F2]; omega) (by rw [len_F2]; omega)
  have close := samples_pseudorandom (I := I ⊕ Fin 2) hard (by simpa using few) test
    (((hA.comp_proj (f := fun (u : I ⊕ Fin 2 → Positions v K × F2) i => u (.inl i)) (by fun_prop)).share (small sixteen)).mono size)
  have ideal : ((unif (I ⊕ Fin 2 → Positions v K × F2)).ex fun u => sign (test u)) = 0 := by
    refine (ex_two_copies error).trans ((ex_congr _ fun u => ?_).trans (Law.ex_const _ 0))
    simp [error, ex_unif_pair, ex_unif_F2, F2.sign_add]
  have real : bias e ^ 2 * ((unif (Secrets v K × (I → Positions v K × Coin))).pr fun ω =>
        (A fun i => noisySample e ω.1 (ω.2 i)) = fun a x => ω.1 a x + ω.1 a 0) ≤
      (unif (Secrets v K × (I ⊕ Fin 2 → Positions v K × Coin))).ex fun ω => sign (test fun i => noisySample e ω.1 (ω.2 i)) := by
    rw [Law.pr_eq, ← Law.ex_const_mul, ex_unif_pair, ex_unif_pair]
    refine Law.ex_mono _ fun σ => le_of_le_of_eq (Law.ex_mono _ fun u => ?_)
      (ex_two_copies fun u s => error (fun i => noisySample e σ (u i)) (noisySample e σ s)).symm
    dsimp only
    split_ifs with found
    · have same (s) : error (fun i => noisySample e σ (u i)) (noisySample e σ s) = sumAt σ 0 + e s.2 := by
        simp only [error, found, sumAt, sum_add_distrib]
        exact (by decide : ∀ x y z : F2, x + y + (x + z) = z + y) _ _ _
      simp only [same, F2.sign_add, Law.ex_const_mul, ex_unif_pair, Law.ex_const, mul_pow, mul_one]
      rcases F2.eq_zero_or_one (sumAt σ 0) with h | h <;> simp only [h, bias, F2.sign_zero, F2.sign_one] <;> exact le_of_eq (by ring)
    · rw [mul_zero]
      exact sq_nonneg _
  rw [Law.ex_sign] at ideal real
  rw [pr_law] at close
  linarith [(abs_le.1 close).1]

end NearLinearGoldreich.Labels
