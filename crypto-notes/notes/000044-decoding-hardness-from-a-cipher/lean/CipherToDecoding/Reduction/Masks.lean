import CipherToDecoding.Cipher.Groups
import CipherToDecoding.Cipher.Relation
import CipherToDecoding.Reduction.Steps
import Shared.Probability.Part

/-!
# Masks

Lemma 10.6. Sum the noisy relation of Lemma 8.2 over a group of random ciphertexts. Since known pairs look uniform, the
plaintexts might as well be independent of the ciphertexts, and then the sum of their monomials is nearly uniform.

The coefficient of the monomial `P₀` is 1 under every instance, so the masking keys need none of the paper's
conditioning.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Matrix Shared

/-- Lemma 8.2 with as many features as `F` has room for. The error rate is at most `2 W² / |F|`. -/
theorem Cipher.exists_relation_of_card (E : Cipher) {R₁ R₂ W : ℕ} (split : R₁ + R₂ = E.rounds)
    (hW : E.n ^ (3 * 2 ^ R₂) = W) :
    ∃ ψ : E.Instance → Monomial E.n (2 ^ R₁) → F2, (∀ ω, mon _ (Pi.single 0 1) ⬝ᵥ ψ ω = 1) ∧
      ∀ (F : Type) [Fintype F] [Nonempty F], ∃ (feat : Block E.n → F → F2) (σ : E.Instance → F → F2),
        (∀ j, HasCirc (feat · j) (3 * E.n)) ∧ (∀ ω, hammingNorm (σ ω) ≤ W) ∧
        (2 * Nat.log 2 (Fintype.card F) + 2 ≤ E.n → ∀ ω,
          ((unif (Block E.n)).pr fun C => mon _ (E.decrypt ω C) ⬝ᵥ ψ ω ≠ feat C ⬝ᵥ σ ω) ≤
            (2 * W * W : ℕ) / Fintype.card F) := by
  obtain ⟨ψ, unit, -, relation⟩ := E.exists_noisy_relation split
  have W_pos : 0 < W := hW ▸ Nat.pow_pos (NeZero.pos _)
  rw [hW] at relation
  refine ⟨ψ, unit, fun F _ _ => ?_⟩
  have card_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  by_cases room : 2 * Nat.log 2 (Fintype.card F) + 2 ≤ E.n ∧ W ≤ Fintype.card F
  swap
  · refine ⟨0, 0, fun _ => (IsProj.const _).hasCirc, fun _ => by simp, fun fits ω => (Law.pr_le_one _ _).trans ?_⟩
    exact (one_le_div card_pos).2 (Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ W_pos).trans' (by omega)))
  let T := Nat.log 2 (Fintype.card F / W)
  have T_le : T ≤ Nat.log 2 (Fintype.card F) := Nat.log_mono_right (Nat.div_le_self _ _)
  obtain ⟨feat, circuit, relation⟩ := relation T F (by omega)
    ((Nat.mul_le_mul_left W (Nat.pow_log_le_self 2 (Nat.div_pos room.2 W_pos).ne')).trans (Nat.mul_div_le _ _))
  choose σ sparse error using relation
  refine ⟨feat, σ, circuit, sparse, fun _ ω => ?_⟩
  rw [← pr_unif_comp (law_bijective (E.encrypt_bijective ω))]
  simp only [decrypt_encrypt]
  refine (error ω).trans ((div_le_div_iff₀ (pow_pos two_pos _) card_pos).2 ?_)
  have next : Fintype.card F < 2 ^ (T + 1) * W :=
    (Nat.div_lt_iff_lt_mul W_pos).1 (Nat.lt_pow_succ_log_self one_lt_two _)
  have : W * Fintype.card F ≤ 2 * W * W * 2 ^ T := (Nat.mul_le_mul_left W next.le).trans_eq (by ring)
  exact_mod_cast this

/-- An equation that fails with probability `p` can be summed over `m` random inputs, and then fails with probability
at most `m p`. -/
theorem pr_sum_ne_le {A : Type} [Finite A] [Nonempty A] {f g : A → F2} {p : ℝ} (m : ℕ)
    (h : ((unif A).pr fun a => f a ≠ g a) ≤ p) :
    ((unif (Fin m → A)).pr fun X => ∑ j, f (X j) ≠ ∑ j, g (X j)) ≤ m * p := by
  have each (j : Fin m) := (pr_unif_comp (law_apply (K := fun _ => A) j) _).trans_le h
  refine le_trans (Law.pr_mono _ fun X wrong => ?_)
    ((Law.pr_exists_le_card_mul_const _ each).trans_eq (by rw [Fintype.card_fin]))
  exact not_forall.1 fun all => wrong (Finset.sum_congr rfl fun j _ => all j)

namespace Secure
variable (E : Secure) {d m : ℕ → ℕ}

theorem feasible_length : Feasible fun s => (E.cipher s).n := (Small.of_poly E.poly).feasible

theorem easy_decrypt (κ : ∀ s, (E.cipher s).Instance) : Easy fun s => (E.cipher s).decrypt (κ s) := by
  obtain ⟨c, bounded⟩ := E.bounded
  have := E.feasible_length
  exact .of_circ (fun s => (bounded s).hasCirc_decrypt (κ s)) (by unfold circuitSize; feasible)

theorem easy_mon [Few fun s => Monomial (E.cipher s).n (d s)] : Easy fun s (P : Block (E.cipher s).n) => mon (d s) P :=
  .pi fun S => .of_circ (fun s => hasCirc_mon (S s)) E.feasible_length

/-- Known pairs look uniform, so we may choose the ciphertexts and replace their plaintexts by independent blocks. -/
theorem alike_decrypt (I J : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [Few I] [Few J] :
    (fun s => (E.instances s).bind fun κ =>
      law fun X : I s → J s → Block (E.cipher s).n => (X, fun i j => (E.cipher s).decrypt κ (X i j))) ≋
    fun s => (unif (I s → J s → Block (E.cipher s).n)).prod (unif (I s → J s → Block (E.cipher s).n)) := by
  refine ((E.hidden fun s => I s × J s).alike.map
    (f := fun s p => (fun i j => p.2 (i, j), fun i j => p.1.2 (i, j))) (.proj fun s => by fun_prop)).congr
    (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_
  all_goals simp only [Law.ex_map, Law.ex_bind, Law.ex_prod, ex_law, Law.ex_const]
  · refine Law.ex_congr _ fun κ => (ex_unif_equiv ⟨fun P i j => (E.cipher s).encrypt κ (P (i, j)),
      fun X (p : I s × J s) => (E.cipher s).decrypt κ (X p.1 p.2), fun _ => by simp, fun _ => by simp⟩ _).symm.trans ?_
    simp only [Equiv.coe_fn_mk, Cipher.decrypt_encrypt]
  · rw [Law.ex_comm, ← ex_unif_equiv (Equiv.curry _ _ _)]
    exact Law.ex_congr _ fun P => (ex_unif_equiv (Equiv.curry _ _ _) _).symm

theorem easy_plainSum [Few fun s => Monomial (E.cipher s).n (d s)] [Few fun s => Fin (m s)]
    (κ : ∀ s, (E.cipher s).Instance) :
    Easy fun s (X : Fin (m s) → Block (E.cipher s).n) => (E.cipher s).plainSum (d s) (κ s) X :=
  Easy.sum (f := fun s (X : Fin (m s) → _) j => mon (d s) ((E.cipher s).decrypt (κ s) (X j)))
    fun j => E.easy_mon.comp ((E.easy_decrypt κ).comp (Easy.id.apply j))

/-- If the groups are large enough for the sum over independent plaintexts to be nearly uniform, then the sums over the
true plaintexts are pseudorandom given the ciphertexts. -/
theorem hidden_plainSum [Few fun s => Monomial (E.cipher s).n (d s)] [Few fun s => Fin (m s)] {ε : ℕ → ℝ}
    (negl : Negl ε) (close : ∀ s, Close (ε s) (sumOfMonomials (E.cipher s).n (d s) (m s)) (unif _))
    (I : ℕ → Type) [∀ s, Fintype (I s)] [Few I] :
    Hidden fun s => (E.instances s).bind fun κ =>
      law fun X : I s → Fin (m s) → Block (E.cipher s).n => (X, fun i => (E.cipher s).plainSum (d s) κ (X i)) := by
  have sums : Easy fun s (P : I s → Fin (m s) → Block (E.cipher s).n) i => ∑ j, mon (d s) (P i j) :=
    .pi fun i => .sum fun j => E.easy_mon.comp ((Easy.id.apply i).apply j)
  have independent := (E.alike_decrypt I fun s => Fin (m s)).map (Easy.id.fst.prodMk (sums.comp Easy.id.snd))
  have uniform := Alike.of_close (Negl.zero.add (negl.feasible_mul (Few.card I))) (.of_forall fun s =>
    (Close.refl (unif (I s → Fin (m s) → Block (E.cipher s).n))).prod ((close s).iid (I s)))
  refine .of_alike_prod (π := fun _ => unif _) <| (independent.congr (fun s => ?_) fun s => ?_).trans
    (uniform.congr (fun _ => rfl) fun s => by rw [← unif_fun])
  · simp only [Law.bind_map, law_map, Cipher.plainSum]
  · rw [sumOfMonomials, Law.iid, ← law_pi_eq_pi]
    exact Law.ext' fun φ => by simp only [Law.ex_map, Law.ex_prod, ex_law]

/-- **Lemma 10.6,** for any split of the rounds that keeps the numbers of monomials and of words small. -/
theorem exists_masks {R₁ R₂ : ℕ → ℕ} (split : ∀ s, R₁ s + R₂ s = (E.cipher s).rounds)
    (monomials : Small fun s => ((E.cipher s).n + 1) ^ 2 ^ R₁ s)
    (words : Small fun s => (E.cipher s).n ^ (3 * 2 ^ R₂ s)) :
    ∃ M : Masks E, M.weight = fun s => (E.cipher s).n ^ (3 * 2 ^ R₂ s) := by
  let W (s) := (E.cipher s).n ^ (3 * 2 ^ R₂ s)
  let m (s) := 2 ^ 2 ^ R₁ s * (((E.cipher s).n + 1) ^ 2 ^ R₁ s + s * s)
  have two (s) : 2 ≤ (E.cipher s).n + 1 := by have := (E.cipher s).three_le; omega
  have small_size : Small m :=
    (monomials.mono fun s => Nat.pow_le_pow_left (two s) (2 ^ R₁ s)).mul (monomials.add (Small.id.mul .id))
  have few_size : Few fun s => Fin (m s) := .fin small_size.feasible fun s =>
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.add_pos_left (Nat.pow_pos (Nat.succ_pos _)) _)
  have small_mon : Small fun s => Fintype.card (Monomial (E.cipher s).n (2 ^ R₁ s)) :=
    monomials.mono fun _ => card_monomial_le
  have (s : ℕ) : Nonempty (Monomial (E.cipher s).n (2 ^ R₁ s)) := ⟨{0}, le_rfl, Nat.one_le_two_pow⟩
  have few_mon : Few fun s => Monomial (E.cipher s).n (2 ^ R₁ s) := .of_card small_mon.feasible
  have distance : Negl fun s => 2 ^ ((E.cipher s).n + 1) ^ 2 ^ R₁ s / 2 ^ (((E.cipher s).n + 1) ^ 2 ^ R₁ s + s * s) :=
    .two_pow_div fun c => (eventually_ge_atTop c).mono fun s hs => Nat.add_le_add_left (Nat.mul_le_mul_right s hs) _
  choose ψ unit relation using fun s => (E.cipher s).exists_relation_of_card (W := W s) (split s) rfl
  refine ⟨{
    degree := fun s => 2 ^ R₁ s, size := m, weight := W, loss := fun s => m s * (2 * W s * W s), few_mon, few_size
    small_mon, small_weight := words, small_loss := small_size.mul (((Small.const 2).mul words).mul words)
    ψ, unit := fun s => mon _ (Pi.single 0 1), unit_ψ := unit
    easy := E.easy_plainSum
    hidden := E.hidden_plainSum distance fun s => close_sumOfMonomials (Nat.two_pow_pos (R₁ s)) _
    relation := fun F _ few => ?_ }, rfl⟩
  -- the features of a group are the sum of the features of its ciphertexts
  have := few.nonempty
  have := E.feasible_length
  choose feat σ circuit sparse error using fun s => relation s (F s)
  have easy_feat : Easy feat := .pi fun j => .of_circ (fun s => circuit s (j s)) (by feasible)
  obtain ⟨c, hc⟩ := Few.card F
  refine ⟨fun s X => ∑ j, feat s (X j), σ, .sum fun j => easy_feat.comp (Easy.id.apply j), sparse, ?_⟩
  filter_upwards [hc, E.long (2 * c + 2), eventually_ge_atTop 1] with s hc long pos κ
  have log_le := (Nat.log_mono_right (b := 2) hc).trans_eq (Nat.log_pow one_lt_two _)
  simp only [Cipher.plainSum, sum_dotProduct]
  exact (pr_sum_ne_le (m s) (error s (by linarith) κ)).trans_eq (by rw [Nat.cast_mul (m s), mul_div_assoc])

end Secure

/-- The split of the rounds for (10.1). Both `d_P` and `J d_C` are `O(s ^ a)` with `a < 1`, where `J ≈ s ^ (ξ - 1)` is
the number of pieces of the seed. This is the reason for the condition `ρ + ξ < 3`. -/
theorem Setting.exists_split (S : Setting) : ∃ a < (1 : ℝ), ∀ᶠ s : ℕ in atTop,
    ∃ R₁ ≤ (S.masking.cipher s).rounds, 2 ^ R₁ ≤ (s : ℝ) ^ a ∧
      2 ^ ((S.masking.cipher s).rounds - R₁) * (⌈(s : ℝ) ^ (S.ξ - 1)⌉₊ + 1) ≤ 6 * (s : ℝ) ^ a := by
  obtain ⟨a, ha⟩ : ∃ a, S.ρ - a + (S.ξ - 1) = a := ⟨(S.ρ + S.ξ - 1) / 2, by ring⟩
  have := S.one_le_ρ
  have := S.one_le_ξ
  have a_lt : a < 1 := by linarith [S.budget]
  refine ⟨a, a_lt, ?_⟩
  filter_upwards [S.degree, eventually_ge_atTop 1] with s degree pos
  have one : (1 : ℝ) ≤ s := by exact_mod_cast pos
  obtain ⟨R₁, R₂, split, plain, cipher⟩ := CipherToDecoding.exists_split (S.masking.cipher s).rounds
    (Real.one_le_rpow (z := a) one (by linarith)) (Real.one_le_rpow (z := S.ρ - a) one (by linarith))
    (by rwa [← Real.rpow_add (by linarith), add_sub_cancel])
  have pieces : (⌈(s : ℝ) ^ (S.ξ - 1)⌉₊ + 1 : ℝ) ≤ 3 * (s : ℝ) ^ (S.ξ - 1) := by
    have := Real.one_le_rpow (z := S.ξ - 1) one (by linarith)
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans this)]
  refine ⟨R₁, by omega, plain, ?_⟩
  rw [← split, Nat.add_sub_cancel_left]
  calc _ ≤ 2 * (s : ℝ) ^ (S.ρ - a) * (3 * (s : ℝ) ^ (S.ξ - 1)) :=
        mul_le_mul cipher pieces (by positivity) (by positivity)
    _ = 6 * (s : ℝ) ^ (S.ρ - a + (S.ξ - 1)) := by rw [Real.rpow_add (by linarith)]; ring
    _ = 6 * (s : ℝ) ^ a := by rw [ha]

/-- **The masks of the reduction.** As in (10.1), even `W ^ J` is small. -/
theorem Setting.masks (S : Setting) :
    ∃ M : Masks S.masking, Small fun s => (M.weight s + 1) ^ (⌈(s : ℝ) ^ (S.ξ - 1)⌉₊ + 1) := by
  obtain ⟨a, a_lt, splits⟩ := S.exists_split
  obtain ⟨R₁, splits⟩ := splits.choice
  have poly := S.masking.poly.add (.const 1)
  have sparse : Small fun s => ((S.masking.cipher s).n ^ (3 * 2 ^ ((S.masking.cipher s).rounds - R₁ s)) + 1) ^
      (⌈(s : ℝ) ^ (S.ξ - 1)⌉₊ + 1) := by
    refine (Small.poly_pow poly (C := 18) a_lt ?_).mono fun s =>
      (Nat.pow_le_pow_left (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by positivity)) _).trans_eq (pow_mul _ _ _).symm
    exact splits.mono fun s split => by push_cast; linarith [split.2.2]
  obtain ⟨M, hM⟩ := S.masking.exists_masks (R₁ := fun s => min (R₁ s) (S.masking.cipher s).rounds)
    (R₂ := fun s => (S.masking.cipher s).rounds - R₁ s) (fun s => by omega)
    (.poly_pow poly (C := 1) a_lt (splits.mono fun s h => by simpa [h.1] using h.2.1))
    (sparse.mono fun s => (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  exact ⟨M, by rwa [hM]⟩

end CipherToDecoding
