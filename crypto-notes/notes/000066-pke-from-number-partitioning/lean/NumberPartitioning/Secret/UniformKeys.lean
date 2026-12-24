import NumberPartitioning.Scheme.Range
import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear

/-!
# An adversary tells honest keys from uniform ones

Under uniform keys the ciphertexts are nearly uniform, by the leftover hash lemma, so they hide the bit. An adversary that
reads the bit must therefore behave differently on honest keys.
-/

noncomputable section
namespace NumberPartitioning.Parameters
open Complexity Cryptography
variable (P : Parameters) {q : ℕ}

/-- The public key of one copy. -/
def honestKey (q : ℕ) [NeZero q] : Law (P.Key q) := (P.keyGen q).map Prod.fst

/-- The sender's coins: for each copy, one entry in each block. -/
abbrev Choices : Type := Fin P.R → Fin P.w → Fin P.m

/-- What the adversary sees, for given keys and given coins of the sender. -/
def viewOf (β : F2) (choices : P.Choices) (keys : Fin P.R → P.Key q) : P.PublicKey × P.Ciphertext :=
  (P.publicKey keys, fun r => P.write (P.ciphertext (keys r) β (choices r)))

/-- What the adversary sees if the keys are drawn from `μ`. -/
def viewFrom (μ : Law (P.Key q)) (β : F2) : Law (P.PublicKey × P.Ciphertext) :=
  (μ.iid (Fin P.R)).bind fun keys => (unif P.Choices).map fun choices => P.viewOf β choices keys

theorem view_eq (β : F2) : (P.scheme.view fun _ => β) = (unif (Modulus P.m)).bind fun q => P.viewFrom (P.honestKey q) β := by
  simp only [Encryption.view, gen_eq, Law.bind_bind, Law.map_bind]
  refine Law.bind_congr _ fun q => ?_
  simp only [viewFrom, honestKey, Law.iid, Law.pi_map, P.enc_eq q.lt, encrypt_eq, ← law_pi_eq_pi]
  rfl

/-! ## Uniform keys hide the bit -/

/-- Two choices differ in some entry, and that entry is uniform. -/
theorem isUniversalHash_ciphertext [NeZero q] (β : F2) : (law fun key : P.Key q => P.ciphertext key β).IsUniversalHash := by
  refine isUniversalHash_of_law_sub fun choice choice' ne => ?_
  obtain ⟨j, differs⟩ := Function.ne_iff.1 ne
  let difference : P.Key q →+ P.Pair q := .mk' (fun key => ∑ i, (key (i, choice i) - key (i, choice' i))) fun key key' => by
    simp only [Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
  refine (law_congr fun key => ?_).trans (law_of_surjective difference fun v =>
    ⟨fun i => if i = (j, choice j) then v else 0, ?_⟩)
  · rw [ciphertext, ciphertext, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]; rfl
  · refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_).trans ?_
    · simp [hi]
    · simp [differs.symm]

theorem uniform_key_hides (q : Modulus P.m) (β : F2) :
    Close (1 / 2 ^ P.m) ((unif (P.Key q)).bind fun key => (unif _).map fun choice => (key, P.ciphertext key β choice))
      ((unif (P.Key q)).prod (unif (P.Pair q))) := by
  have choices : (unif (Fin P.w → Fin P.m)).collision ≤ 1 / (2 ^ P.m) ^ 4 := Law.collision_le _ fun choice => by
    rw [mass_unif, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul']
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast P.two_pow_le_choices)
  have values : (Fintype.card (P.Pair q) : ℝ) ≤ 2 ^ P.m * 2 ^ P.m := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    exact_mod_cast Nat.mul_le_mul q.lt.le P.p_le_two_pow
  refine (leftover_hash (P.isUniversalHash_ciphertext β) choices).mono ((half_le_self (Real.sqrt_nonneg _)).trans ?_)
  rw [Real.sqrt_le_left (by positivity)]
  exact (mul_le_mul_of_nonneg_right values (by positivity)).trans (le_of_eq (by field_simp))

theorem uniform_keys_hide (q : Modulus P.m) :
    Close (P.R * (2 * (1 / 2 ^ P.m))) (P.viewFrom (unif (P.Key q)) 0) (P.viewFrom (unif (P.Key q)) 1) := by
  have close := (((P.uniform_key_hides q 0).trans (P.uniform_key_hides q 1).symm).iid (Fin P.R)).map fun v =>
    (P.publicKey fun r => (v r).1, fun r => P.write (v r).2)
  simp only [Law.iid, Law.pi_bind, Law.pi_map, Fintype.card_fin, ← two_mul] at close
  rw [viewFrom, viewFrom, unif_fun (Fin P.R)]
  exact close

/-! ## The test -/

/-- For some prime, some bit and some coins of the sender, running the adversary on the resulting view tells `R` honest keys
from uniform ones. -/
theorem tells_keys_from_uniform {P : Parameters} {E : P.Scheme} {B : ℕ} (range : P.InRange B) (rounding : P.IsRounding E)
    {D : P.PublicKey × P.Ciphertext → Law F2} (breaks : 1 / B ≤ advantage D (E.view fun _ => 0) (E.view fun _ => 1)) :
    ∃ (q : Modulus P.m) (β : F2) (choices : P.Choices), 1 / B / 4 <
      advantage (fun keys => D (P.viewOf β choices keys)) ((P.honestKey q).iid (Fin P.R)) ((unif _).iid (Fin P.R)) := by
  by_contra! small
  let accepts (ρ : Law (P.PublicKey × P.Ciphertext)) : ℝ := (ρ.bind D).pr (· = 1)
  have to_uniform (q : Modulus P.m) (β : F2) :
      |accepts (P.viewFrom (P.honestKey q) β) - accepts (P.viewFrom (unif (P.Key q)) β)| ≤ 1 / B / 4 := by
    have swap (μ : Law (P.Key q)) := Law.ex_comm (μ.iid (Fin P.R)) (unif P.Choices) fun keys choices =>
      (D (P.viewOf β choices keys)).pr (· = 1)
    exact (congrArg₂ (fun x y => |x - y|) (swap _) (swap _)).trans_le (Law.abs_ex_sub_le_const _ (small q β))
  have unrounded : |accepts (P.scheme.view fun _ => 0) - accepts (P.scheme.view fun _ => 1)| ≤
      1 / B / 2 + P.R * (2 * (1 / 2 ^ P.m)) := by
    rw [view_eq, view_eq]
    refine Law.abs_ex_sub_le_const (unif (Modulus P.m)) (φ := fun q => accepts (P.viewFrom (P.honestKey q) 0))
      (ψ := fun q => accepts (P.viewFrom (P.honestKey q) 1)) fun q => ?_
    have hides : |accepts _ - accepts _| ≤ _ := (P.uniform_keys_hide q).bind_left D (· = 1)
    have zero := to_uniform q 0
    have one := to_uniform q 1
    rw [abs_le] at hides zero one ⊢
    constructor <;> linarith [hides.1, hides.2, zero.1, zero.2, one.1, one.2]
  have rounded (β : F2) : |accepts (E.view fun _ => β) - accepts (P.scheme.view fun _ => β)| ≤ 1 / 8 ^ P.m + 1 / 8 ^ P.m :=
    (rounding.gen.bind_bind fun k => (rounding.enc k.1 β).map _).bind_left D (· = 1)
  -- The errors are negligible beside 1 / B.
  have B_pos : (0 : ℝ) < B := Nat.cast_pos.2 range.pos
  have hashing : (P.R : ℝ) * (16 * (1 / 2 ^ P.m)) ≤ 1 / B :=
    (mul_le_mul (Nat.cast_le.2 range.R_le) (by exact_mod_cast range.negligible 16 2) (by positivity) B_pos.le).trans
      (le_of_eq (show (B : ℝ) * (1 / B ^ 2) = _ by field_simp))
  have precision : (1 : ℝ) / 8 ^ P.m ≤ 1 / 2 ^ P.m :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ zero_le_two (by norm_num) _)
  have negligible := range.negligible 32 1
  rw [pow_one, Nat.cast_ofNat] at negligible
  refine absurd breaks (not_le.2 (show |accepts _ - accepts _| < _ from abs_lt.2 ?_))
  have zero := abs_le.1 (rounded 0)
  have one := abs_le.1 (rounded 1)
  rw [abs_le] at unrounded
  constructor <;> linarith [unrounded.1, unrounded.2, zero.1, zero.2, one.1, one.2, one_div_pos.2 B_pos]

end NumberPartitioning.Parameters
