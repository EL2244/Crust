import RandomWiring.Obstruction.LargeBlocks
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding

/-!
# Key recovery can be hard, but not above the exponent 1

For the cipher `x ↦ x + f k`, recovering the key means inverting `f`. By counting circuits, some permutation `f` is hard
to invert at exponential size. Exhaustive search breaks every cipher.
-/

namespace RandomWiring.Sanity
open Complexity Cryptography Filter

section
variable {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] [Finite X] [Nonempty X] {f : X → X} {Z : ℕ} {δ : ℝ}

theorem approxEquivalent_add_iff (two_le : 2 ≤ len X) {k' k : X} :
    ApproxEquivalent (fun k x => x + f k) k' k ↔ f k' = f k := by
  refine ⟨fun close => by_contra fun ne => ?_, fun same => ?_⟩
  · rw [ApproxEquivalent, Law.pr_eq_one _ fun x same => ne (add_left_cancel same),
      le_div_iff₀ (by exact_mod_cast (by omega : 0 < len X)), one_mul] at close
    have : len X ≤ 1 := by exact_mod_cast close
    omega
  · rw [ApproxEquivalent, Law.pr_eq_zero _ fun x ne => ne (by rw [same])]
    positivity

/-- An attacker on the key inverts `f`: the codebook consists of the bits of `f k` and their negations. -/
theorem keyRecoveryHard_of_oneWay (two_le : 2 ≤ len X) (hard : OneWay f (Z + len X) δ) :
    KeyRecoveryHard (fun k x => x + f k) (unif X) Z δ := fun A size => by
  let select (p : X × X) (x : X) : X := (bitsEquiv X).symm fun i => if bit i x = 0 then bit i p.1 else bit i p.2
  have wires : IsProj select := fun ⟨x, i⟩ => by
    show (fun p => bit i (select p x)) ∈ _
    simp only [select, bit_bitsEquiv_symm]
    exact IsProj.ite (bit i x = 0) (IsProj.id.fst.bit i) (IsProj.id.snd.bit i) ()
  have both := (IsProj.id.hasCirc (s := 0)).prodMk
    ((IsProj.id.hasCirc (s := 0)).add ((IsProj.const ((bitsEquiv X).symm 1)).hasCirc (s := 0)))
  have codebook : HasCirc (fun y x : X => x + y) (len X) := ((wires.comp_circ both).congr fun y => funext fun x =>
    Faithful.inj (funext fun i => by
      rcases F2.eq_zero_or_one (bit i x) with h | h <;>
        simp [bits, select, bit_bitsEquiv_symm, LinearBits.bit_add, h, add_comm])).mono (by omega)
  simpa only [approxEquivalent_add_iff two_le] using hard _ (size.comp codebook)

/-- Conversely, an inverter finds the key from the ciphertext of 0. -/
theorem oneWay_of_keyRecoveryHard (two_le : 2 ≤ len X) (hard : KeyRecoveryHard (fun k x => x + f k) (unif X) Z δ) :
    OneWay f Z δ := fun A size => by
  simpa only [approxEquivalent_add_iff two_le, zero_add] using
    hard _ (size.comp_proj (IsProj.apply (δ := fun _ => X) (0 : X)))

end

/-- Some function agrees with every circuit of size `s` on at most 3/4 of the inputs. -/
theorem exists_hard_on_average {m s : ℕ} (pos : 0 < m) (small : 8 * (m * (2 * s + 1)) ≤ 2 ^ m) (one_le : 1 ≤ s) :
    ∃ g : Str m → F2, ∀ h : Str m → F2, HasCirc h s → ((unif _).pr fun u => h u = g u) ≤ 3 / 4 := by
  classical
  obtain ⟨A, few, all⟩ := exists_finset_inSize (Fin m) s
  let agree (h : (Fin m → Bool) → Bool) (u : Str m) (b : F2) : Prop := b = F2.ofBool (h fun i => F2.toBool (u i))
  have tail (h) := Law.hoeffding_count_upper (fun _ : Str m => unif F2) Finset.univ (agree h) (p := 1 / 2) (ε := 1 / 4)
    (fun u _ => by rw [pr_unif_eq, ZMod.card]; norm_num) (by norm_num)
  have card : (Finset.univ : Finset (Str m)).card = 2 ^ m := by simp
  have count : (A.card : ℝ) < Real.exp (2 ^ m / 8) :=
    calc (A.card : ℝ) ≤ (2 ^ m : ℕ) ^ (2 * s + 1) := by
          exact_mod_cast few.trans (Nat.pow_le_pow_left (by rw [Fintype.card_fin]; nlinarith) _)
      _ = 2 ^ (m * (2 * s + 1)) := by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      _ < Real.exp 1 ^ (m * (2 * s + 1)) :=
          pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp one_ne_zero]) zero_le_two (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp, le_div_iff₀ (by norm_num), mul_comm]
          exact_mod_cast small
  obtain ⟨g, -, far⟩ := Law.exists_not_of_pr_lt_one _ <|
    (Law.pr_exists_mem_le_card_mul _ A fun h _ => tail h).trans_lt <| by
      rw [card, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact count.trans_eq (congrArg Real.exp (by push_cast; ring))
  refine ⟨g, fun h size => ?_⟩
  have boolean : HasCirc (fun x : Fin m → Bool => F2.toBool (h fun i => F2.ofBool (x i))) s :=
    (size.comp_proj (.pi fun i => (IsProj.apply i).ofBool)).toBool
  have less := not_le.1 fun le => far ⟨_, all _ boolean.inSize, le⟩
  simp only [agree, F2.ofBool_toBool, Finset.card_univ] at less
  rw [pr_unif, div_le_iff₀ (by positivity)]
  simp only [eq_comm (b := g _)]
  linarith

/-- **Key recovery can be hard at exponential size.** For some permutation `f` of the blocks of `m + 1` bits, no circuit of
size `Z` recovers more than 3/4 of the keys of `x ↦ x + f k`, as long as `8 m (2 Z + 2 m + 5) ≤ 2 ^ m`. -/
theorem exists_keyRecoveryHard {m Z : ℕ} (pos : 0 < m) (small : 8 * (m * (2 * Z + 2 * m + 5)) ≤ 2 ^ m) :
    ∃ f : Equiv.Perm (Str m × F2), KeyRecoveryHard (fun k x => x + f k) (unif _) Z (3 / 4) := by
  have length : len (Str m × F2) = m + 1 := by simp
  obtain ⟨g, hard⟩ := exists_hard_on_average (s := Z + (m + 1) + 1) pos (by convert small using 3; ring) (by omega)
  have twice : Function.Involutive fun k : Str m × F2 => (k.1, k.2 + g k.1) := fun k =>
    Prod.ext rfl (LinearBits.add_add_cancel_right _ _)
  refine ⟨twice.toPerm _, keyRecoveryHard_of_oneWay (by omega) fun A size => ?_⟩
  rw [← pr_unif_equiv (twice.toPerm _), ← unif_prod_unif, Law.pr_prod']
  refine Law.ex_le_const _ fun c => le_trans (Law.pr_mono _ fun u inverts => ?_) (hard (fun u => (A (u, c)).2 + c) ?_)
  · have found : A (u, c) = (u, c + g u) := by
      have := (twice.toPerm _).injective inverts
      simpa [Function.Involutive.toPerm, LinearBits.add_add_cancel_right] using this
    rw [found, LinearBits.add_add_cancel_middle]
  · simpa [length] using (IsProj.id.snd.comp_circ (size.comp_proj (IsProj.id.prodMk (.const c)))).add
      ((IsProj.const c).hasCirc (s := 0))

/-- An attacker can compare its input with the codebook of each key. -/
theorem not_keyRecoveryHard_of_search {K X : Type} [Bits K] [Bits X] [Faithful X] [Fintype K] [Nonempty K] [Finite X]
    [Nonempty X] (E : K → X → X) (keys : Law K) {δ : ℝ} (δ_lt : δ < 1) :
    ¬KeyRecoveryHard E keys (Fintype.card K * (len (X → X) + 3 * len K)) δ := fun hard => by
  classical
  obtain ⟨A, size, finds⟩ := exists_hasCirc_passing (s := 0) (fun k => hasCirc_eq_const (E k)) fun k =>
    (IsProj.const k).hasCirc
  refine δ_lt.not_ge ((Law.pr_eq_one _ fun k => ?_).symm.trans_le (hard A size))
  obtain ⟨k', passes, found⟩ := finds (E k) ⟨k, ite_eq_left rfl⟩
  have same : E k = E k' := by_contra fun ne => zero_ne_one ((ite_eq_right ne).symm.trans passes)
  rw [found, ApproxEquivalent, Law.pr_eq_zero _ fun _ ne => ne (by rw [same])]
  positivity

/-- So the assumption fails above the exponent 1, for any number of rounds. -/
theorem not_hardAtExponent_of_one_lt {F : Type} [Words F] {a : ℕ} (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F)
    (three_le : 3 ≤ a) (r : ℕ → ℕ) {s : ℝ} (one_lt : 1 < s) : ¬HardAtExponent S M r s := fun hard => by
  have fits : ∀ᶠ n : ℕ in atTop, 2 ^ n * (2 ^ n * n + 3 * n) ≤ subexp s n := by unfold subexp; growth
  obtain ⟨h, hard, fits⟩ := (hard.and ((tendsto_blockLength F three_le).eventually fits)).exists
  rw [Law.pr_eq_zero _ fun (W, c) hard => not_keyRecoveryHard_of_search _ _ (by norm_num) fun A size =>
    hard A (size.mono (by rwa [len_fun, card_eq_two_pow_len, len_state]))] at hard
  norm_num at hard

end RandomWiring.Sanity
