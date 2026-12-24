import CipherToDecoding.Attacks.Elimination
import CipherToDecoding.Cipher.Windows
import Shared.Probability.Part

/-!
# The two attacks on known pairs, at one block length

Lemma 16.1 and Proposition 16.2. For each guess, the attack discards some ciphertexts and asks whether the remaining
pairs satisfy a relation between monomials of the plaintext and features of the ciphertext. A discarded pair simply
counts as a row of zeros, so that known pairs are always accepted. One number `B` bounds all the sizes.
-/

noncomputable section
namespace CipherToDecoding.Attacks
open Complexity Cryptography Matrix Fintype

variable {E : Cipher} {q size q' size' a d B : ℕ}

/-- A circuit accepts `q` known pairs of every instance, and rarely accepts uniform pairs. -/
def Distinguishable (E : Cipher) (q size : ℕ) : Prop :=
  ∃ D : E.Pairs q → F2, HasCirc D size ∧ (∀ ω, (E.knownPairs ω q).pr (D · = 1) = 1) ∧ (unif _).pr (D · = 1) ≤ 1 / 100

theorem Distinguishable.mono (h : Distinguishable E q size) (hq : q ≤ q') (hs : size ≤ size') :
    Distinguishable E q' size' := by
  obtain ⟨D, circuit, known, uniform⟩ := h
  refine ⟨fun pairs => D fun i => pairs (Fin.castLE hq i), (circuit.comp_proj (.pi fun _ => .apply _)).mono hs,
    fun ω => ?_, (pr_unif_comp (law_restrict (Fin.castLE_injective hq)) (D · = 1)).trans_le uniform⟩
  refine Eq.trans ?_ (known ω)
  simp only [Cipher.knownPairs, examples, pr_law]
  exact pr_unif_comp (law_restrict (Fin.castLE_injective hq))
    fun P : Fin q → Block E.n => D (fun i => (P i, E.encrypt ω (P i))) = 1

/-- The cost of the attack: `6 B²` pairs, and `2 ^ a` Gaussian eliminations on matrices of that height. -/
def BrokenByElimination (E : Cipher) (a B : ℕ) : Prop := Distinguishable E (6 * B ^ 2) (2 ^ a * (30 * (7 * B ^ 2) ^ 5))

/-! ## The row of one pair -/

section Row
variable {n : ℕ} {F : Type} {keep : Block n → F2} {feat : Block n → F → F2}

/-- The monomials of the plaintext followed by the features of the ciphertext, or zeros if the pair is not kept. -/
def row (d : ℕ) (keep : Block n → F2) (feat : Block n → F → F2) (p : Block n × Block n) : Monomial n d ⊕ F → F2 :=
  keep p.2 • Sum.elim (mon d p.1) (feat p.2)

variable [NeZero n]

theorem hasCirc_row (easy_keep : HasCirc keep B) (easy_feat : ∀ j, HasCirc (feat · j) B) (large : n ≤ B)
    (j : Monomial n d ⊕ F) : HasCirc (row d keep feat · j) (2 * B + 1) := by
  have entry : HasCirc (fun p : Block n × Block n => Sum.elim (mon d p.1) (feat p.2) j) B := by
    rcases j with S | j
    exacts [((hasCirc_mon S).comp_proj IsProj.id.fst).mono large, (easy_feat j).comp_proj IsProj.id.snd]
  exact ((easy_keep.comp_proj IsProj.id.snd).mul entry).mono (by omega)

variable [Fintype F]

theorem row_dotProduct_eq_zero {p : Block n × Block n} {ψ : Monomial n d → F2} {c : F → F2} :
    row d keep feat p ⬝ᵥ Sum.elim ψ c = 0 ↔ (keep p.2 = 1 → mon d p.1 ⬝ᵥ ψ = feat p.2 ⬝ᵥ c) := by
  rw [row, smul_dotProduct, sumElim_dotProduct_sumElim, smul_eq_mul]
  exact (by decide : ∀ k u v : F2, k * (u + v) = 0 ↔ (k = 1 → u = v)) _ _ _

/-- A uniform pair is often kept, and then its plaintext may well violate a given relation. -/
theorem pr_row_dotProduct_le (often : 1 / 2 ≤ (unif (Block n)).pr (keep · = 1)) {ψ : Monomial n d → F2}
    (nonzero : ψ ≠ 0) (c : F → F2) :
    ((unif _).pr fun p => row d keep feat p ⬝ᵥ Sum.elim ψ c = 0) ≤ 1 - 1 / (2 * 2 ^ d : ℕ) := by
  rw [← unif_prod_unif, Law.pr_prod']
  refine (Law.ex_mono _ (ψ := fun C => if keep C = 1 then 1 - 1 / 2 ^ d else 1) fun C => ?_).trans ?_
  · split_ifs with kept
    · simpa only [row_dotProduct_eq_zero, kept, forall_const] using pr_mon_dotProduct_le nonzero (feat C ⬝ᵥ c)
    · exact Law.pr_le_one _ _
  · rw [Law.ex_ite, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← one_div_mul_one_div]
    linarith [mul_le_mul_of_nonneg_right often (by positivity : (0 : ℝ) ≤ 1 / 2 ^ d)]

end Row

/-! ## The attacks -/

/-- **Lemma 16.1.** Suppose that each guess in `G` keeps half of all ciphertexts, and that under every instance the
pairs kept by some guess satisfy a relation. Then Gaussian elimination tells known pairs from uniform ones. -/
theorem broken_of_relation {G F : Type} [Fintype G] [Fintype F] (keep : G → Block E.n → F2)
    (feat : Block E.n → F → F2) (often : ∀ x, 1 / 2 ≤ (unif (Block E.n)).pr (keep x · = 1))
    (relation : ∀ ω, ∃ x ψ c, mon d (Pi.single 0 1) ⬝ᵥ ψ = 1 ∧
      ∀ P, keep x (E.encrypt ω P) = 1 → mon d P ⬝ᵥ ψ = feat (E.encrypt ω P) ⬝ᵥ c)
    (easy_keep : ∀ x, HasCirc (keep x) B) (easy_feat : ∀ j, HasCirc (feat · j) B) (guesses : card G ≤ 2 ^ a)
    (monomials : (E.n + 1) ^ d ≤ B) (features : card F ≤ B) (large : E.n + a + 7 ≤ B) : BrokenByElimination E a B := by
  let unit : Monomial E.n d ⊕ F → F2 := Sum.elim (mon d (Pi.single 0 1)) 0
  have unit_dot (ψ c) : unit ⬝ᵥ Sum.elim ψ c = mon d (Pi.single 0 1) ⬝ᵥ ψ := by
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  have square : B ≤ B ^ 2 := Nat.le_self_pow two_ne_zero B
  have columns : card (Monomial E.n d ⊕ F) ≤ 2 * B := by
    have := card_monomial_le (n := E.n) (d := d)
    rw [card_sum]
    omega
  obtain ⟨D, circuit, accepts⟩ := exists_circuit_some_guess fun x : G =>
    exists_circuit_hasRelation (N := 7 * B ^ 2) unit
      (rows := fun (pairs : E.Pairs (6 * B ^ 2)) i => row d (keep x) feat (pairs i))
      (fun i j => ((hasCirc_row (easy_keep x) easy_feat (by omega) j).comp_proj (.apply i)).mono (by omega))
      (by rw [card_fin]; omega) (by omega)
  refine ⟨D, circuit.mono ?_, fun ω => ?_, ?_⟩
  · have pos : 0 < (7 * B ^ 2) ^ 5 := Nat.pow_pos (by omega)
    exact Nat.mul_lt_mul_of_le_of_lt guesses (by omega) (Nat.two_pow_pos a)
  · -- known pairs satisfy the relation under the right guess
    obtain ⟨x, ψ, c, one, holds⟩ := relation ω
    rw [Cipher.knownPairs, examples, pr_law]
    exact Law.pr_eq_one _ fun P =>
      (accepts _).2 ⟨x, Sum.elim ψ c, (unit_dot ψ c).trans one, fun i => row_dotProduct_eq_zero.2 (holds (P i))⟩
  · -- uniform pairs probably satisfy no relation under any guess
    have fails (x v) (hv : unit ⬝ᵥ v = 1) :
        ((unif _).pr fun p => row d (keep x) feat p ⬝ᵥ v = 0) ≤ 1 - 1 / (2 * 2 ^ d : ℕ) := by
      obtain ⟨ψ, c, rfl⟩ : ∃ ψ c, v = Sum.elim ψ c := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
      exact pr_row_dotProduct_le (often x) (ne_zero_of_dotProduct_eq_one ((unit_dot ψ c).symm.trans hv)) c
    have degree : 2 ^ d ≤ B := (Nat.pow_le_pow_left (by have := E.three_le; omega) d).trans monomials
    rw [Law.pr_congr _ accepts]
    calc _ ≤ card G * (1 / 2 ^ (a + 7) : ℝ) := Law.pr_exists_le_card_mul_const _ fun x =>
          pr_hasRelation_le (row d (keep x) feat) (by positivity) (fails x) <|
            (Nat.mul_le_mul (by omega : _ ≤ 2 * B) (by omega : _ ≤ 3 * B)).trans_eq (by rw [card_fin]; ring)
      _ ≤ 2 ^ a * (1 / 2 ^ (a + 7) : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast guesses) (by positivity)
      _ = 1 / 2 ^ 7 := by rw [pow_add]; field_simp
      _ ≤ 1 / 100 := by norm_num

/-- **Proposition 16.2(a): interpolation.** The ciphertext has degree at most `2 ^ (R + 1)` in the plaintext. There is
nothing to guess, and the features are the bits of the ciphertext and the constant 1. -/
theorem broken_by_interpolation (monomials : (E.n + 1) ^ (2 ^ E.rounds * 2) ≤ B) (large : E.n + 7 ≤ B) :
    BrokenByElimination E 0 B := by
  refine broken_of_relation (G := Unit) (fun _ _ => 1) (fun C (o : Option (ZMod E.n)) => o.elim 1 C)
    (fun _ => by rw [Law.pr_eq_one _ fun _ => rfl]; norm_num) (fun ω => ?_) (fun _ => (IsProj.const _).hasCirc)
    (fun o => ((IsProj.const 1).elim o .id).hasCirc) le_rfl monomials (by rw [card_option, ZMod.card]; omega) large
  obtain ⟨i, ψ, one, hψ⟩ := exists_bit_eq_mon (E.encrypt_bijective ω).1 fun i =>
    (degLE_chi (E.degLE_state ω le_rfl) i).add (.const _)
  exact ⟨(), ψ, Pi.single (some i) 1 + Pi.single none (E.encrypt ω 0 i), one,
    fun P _ => by rw [hψ, dotProduct_add, dotProduct_single, dotProduct_single]; simp⟩

theorem half_le_pr_separated {n g ℓ : ℕ} [NeZero n] (fits : 2 * ℓ ≤ n) (blocked : 4 * (n + 1) ≤ 2 ^ ℓ) (k : Block n) :
    1 / 2 ≤ (unif (Block n)).pr (separated (markedBits g ℓ k) · = 1) := by
  have rare := pr_not_separated (g := g) k fits
  have few : (n / g + 1) * 2 * 2 ≤ 1 * 2 ^ ℓ := by have := Nat.div_le_self n g; omega
  have half : (n / g + 1 : ℕ) * (2 / 2 ^ ℓ : ℝ) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    exact_mod_cast few
  rw [Law.pr_not] at rare
  linarith

/-- **Proposition 16.2(b): guessing the marked bits.** Keep the separated ciphertexts, and interpolate a middle bit from
both ends. -/
theorem broken_by_guessing {R₁ R₂ g ℓ : ℕ} (split : R₁ + R₂ = E.rounds) (pos : 0 < g) (fits : 2 * ℓ ≤ E.n)
    (blocked : 4 * (E.n + 1) ≤ 2 ^ ℓ) (marked : (E.n / g + 1) * (2 * ℓ + 3) ≤ a) (monomials : (E.n + 1) ^ 2 ^ R₁ ≤ B)
    (windows : (E.n * 2 ^ (g + 2 * ℓ)) ^ 2 ^ R₂ ≤ B) (large : E.n + a + 7 ≤ B) : BrokenByElimination E a B := by
  refine broken_of_relation (G := {x : Marked E.n g ℓ → F2 // ∃ k, markedBits g ℓ k = x})
    (fun x => separated x.val) (win (g + 2 * ℓ) (2 ^ R₂)) ?_ (fun ω => ?_)
    (fun x => (hasCirc_separated x.val).mono (by omega))
    (fun t => (hasCirc_win t).mono ?_) ((card_subtype_le _).trans ?_) monomials (card_windows.trans_le windows) large
  · rintro ⟨_, k, rfl⟩
    exact half_le_pr_separated fits blocked k
  · obtain ⟨ψ, f, one, degree, middle, -⟩ := E.exists_middle_bit ω split
    obtain ⟨c, hc⟩ := exists_eq_win_dotProduct pos degree ℓ (E.finalKey ω.1)
    exact ⟨⟨_, E.finalKey ω.1, rfl⟩, ψ, c, one, fun P kept => (middle P).trans (hc _ kept)⟩
  · refine Nat.lt_two_pow_self.le.trans (le_trans ?_ windows)
    rw [pow_mul', pow_succ']
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by have := E.three_le; omega)) _
  · simp only [card_fun, card_prod, card_fin, ZMod.card]
    exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (by omega)).trans marked)

end CipherToDecoding.Attacks
