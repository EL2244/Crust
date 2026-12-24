import Shared.Cryptography.PublicKey.Notions
import VariableDensity.Monotonicity
import VariableDensity.Scheme.Correctness

/-!
# The scheme is secure if LPN is hard (Lemma 3.4)

LPN is used twice in each repetition. With the secret `v` and the rows of `H`, it lets us replace `z` by a uniform vector.
The columns of `H` and the vector `z` are then `N + 1` uniform vectors, and the ciphertext lists their labels under the
secret `v'`.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Matrix Noise

variable {N S T : ℕ} {ε : ℝ}

/-- What the eavesdropper sees in one repetition, if the public key is drawn from `keys`. -/
def viewUnder (keys : Law (Matrix (Fin N) (Fin N) F2 × Str N)) (m : F2) :
    Law ((Matrix (Fin N) (Fin N) F2 × Str N) × Str N × F2) :=
  keys.bind fun pk => (encOnce pk.1 pk.2 m).map (pk, ·)

/-- For fixed coins of the sender, a small circuit computes the ciphertext from the public key. -/
theorem hasCirc_ciphertext (v' e' : Str N) (e'' m : F2) :
    HasCirc (fun pk : Matrix (Fin N) (Fin N) F2 × Str N => (pk, pk.1ᵀ *ᵥ v' + e', m + pk.2 ⬝ᵥ v' + e''))
      (2 * (N + 1) ^ 2) := by
  have free {Y : Type} [Bits Y] {f : Matrix (Fin N) (Fin N) F2 × Str N → Y} (wires : IsProj f) : HasCirc f 0 := wires.hasCirc
  have transpose := free (f := fun pk => pk.1ᵀ) (by fun_prop)
  have z' := ringCirc_F2.addVec (ringCirc_F2.mulVec transpose (free (.const v'))) (free (.const e'))
  have c := ((free (.const m)).add (ringCirc_F2.dotProduct (free IsProj.id.snd) (free (.const v')))).add (free (.const e''))
  exact ((free .id).prodMk (z'.prodMk c)).mono (by simp only [Fintype.card_fin, len_F2]; linarith [N.zero_le])

/-- So the public key may be replaced by an indistinguishable one. -/
theorem viewUnder_indist {keys keys' : Law (Matrix (Fin N) (Fin N) F2 × Str N)} (h : keys ≈[T, ε] keys')
    (room : S + 2 * (N + 1) ^ 2 ≤ T) (m : F2) : viewUnder keys m ≈[S, ε] viewUnder keys' m := by
  let coins := (fixedWeight N (h₀ N)).prod ((bernoulliBits (Fin N) (η₀ N)).prod (bernoulliBit (η₀ N)))
  have coins_first (keys) : viewUnder keys m =
      coins.bind fun c => keys.map fun pk => (pk, pk.1ᵀ *ᵥ c.1 + c.2.1, m + pk.2 ⬝ᵥ c.1 + c.2.2) :=
    keys.bind_comm coins fun pk c => .pure (pk, pk.1ᵀ *ᵥ c.1 + c.2.1, m + pk.2 ⬝ᵥ c.1 + c.2.2)
  rw [coins_first, coins_first]
  exact .bind coins fun c => h.map (hasCirc_ciphertext c.1 c.2.1 c.2.2 m) room

/-- Under a uniform public key, the eavesdropper sees `N + 1` samples of LPN, with `m` added to the last label. -/
theorem viewUnder_unif (hard : (sparseSecretLPN N (h₀ N) (η₀ N) (N + 1)).DecisionHard T ε) (m : F2) :
    viewUnder (N := N) (unif _) m ≈[T, ε] unif _ := by
  let key (A : Matrix (Fin (N + 1)) (Fin N) F2) := (of fun i (j : Fin N) => A j.castSucc i, fun i => A (.last N) i)
  let text (labels : Str (N + 1)) := (fun j : Fin N => labels j.castSucc, m + labels (.last N))
  have key_unif : law key = unif _ :=
    law_additive (fun _ _ => rfl) fun pk => ⟨of (Fin.snoc (fun j i => pk.1 i j) pk.2), by ext <;> simp [key]⟩
  have text_unif : law text = unif _ := law_bijective <| Function.bijective_iff_has_inverse.2
    ⟨fun c => Fin.snoc c.1 (c.2 - m), fun y => by simp only [text, add_sub_cancel_left]; exact Fin.snoc_init_self y,
      fun c => by simp [text]⟩
  have wires : IsProj key := by fun_prop
  convert Indist.map_shift hard (f := fun p => (key p.1, text p.2))
    (.prodMk (wires.comp IsProj.id.fst).isShift (by simp only [text]; fun_prop)) using 1
  · simp only [← key_unif, viewUnder, encOnce, text, sparseSecretLPN, NoisyEquations.sample_eq, bernoulliBits, Law.iid,
      Law.pi_finSnoc (n := N), Law.bind_map, Law.map_map, Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last, add_assoc m]
    rfl
  · rw [← unif_prod_unif, ← key_unif, ← text_unif]
    rfl

/-- For either message, the public key and the ciphertext of one repetition look uniform. -/
theorem repetition_hides (hard : (sparseSecretLPN N (h₀ N) (η₀ N) (N + 1)).DecisionHard T ε)
    (room : S + 2 * (N + 1) ^ 2 ≤ T) : (repetition N).Hides S (4 * ε) := by
  have key : (genOnce N).map Prod.fst ≈[T, ε] unif _ := by
    rw [← unif_prod_unif]
    exact fewer_equations hard N.le_succ
  have view (m : F2) : ((repetition N).view fun _ => m) ≈[S, ε + ε] unif _ :=
    (viewUnder_indist key room m).trans ((viewUnder_unif hard m).mono (by omega) le_rfl)
  exact fun m m' => ((view m).trans (view m').symm).mono le_rfl (by linarith)

/-- A hybrid argument over the repetitions loses another factor `N`. -/
theorem security_from_lpn : SecurityFromLPN := by
  intro N large L enough hard
  have four : (4 : ℝ) ≤ N := by exact_mod_cast large
  have scale : (2 : ℝ) ^ (2 * lg N) = (N : ℝ) ^ 2 := by rw [Real.two_rpow_mul_logb (by linarith), Real.rpow_two]
  have room : size (L - 2 * lg N) + 2 * (N + 1) ^ 2 ≤ size L := by
    have above : N ≤ size (L - 2 * lg N) := le_size_iff.2 (Real.le_rpow_of_logb_le one_lt_two (by linarith))
    have below : size (L - 2 * lg N) * N ^ 2 ≤ size L := size_sub_mul_le (by rw [scale, Nat.cast_pow])
    have square : 4 * N ≤ N ^ 2 := by nlinarith only [large]
    nlinarith only [large, above, below, square]
  rw [SchemeIsSecure, scheme_eq_vote]
  refine ((repetition_hides (fewer_equations hard (by nlinarith only [room])) room).copies _ _).mono le_rfl ?_
  calc _ = 2 ^ (-L) * (N * 4 : ℝ) := by rw [Fintype.card_fin]; ring
    _ ≤ 2 ^ (-L) * (N : ℝ) ^ 2 := by rw [sq]; gcongr
    _ = _ := by rw [← scale, ← Real.rpow_add two_pos, neg_sub, neg_add_eq_sub]

/-- A message is only one bit, so it hardly helps the attacker to choose the two messages after seeing the public key. -/
theorem SchemeIsSecure.cpa {L : ℝ} (secure : SchemeIsSecure N (L + 2)) (nonneg : 0 ≤ L) :
    (scheme N).CPA (size L) (2 ^ (-L)) := by
  have one : (1 : ℝ) ≤ 2 ^ L := Real.one_le_rpow one_le_two nonneg
  have four : (2 : ℝ) ^ (L + 2) = 2 ^ L * 4 := by rw [Real.rpow_add two_pos, Real.rpow_two]; norm_num
  have room : 2 * size L + 1 ≤ size (L + 2) := le_size_iff.2 (by push_cast; linarith [size_le L])
  refine Encryption.CPA.mono (Encryption.Hides.mono secure room le_rfl).cpa le_rfl ?_
  rw [Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two, four, mul_inv]
  linarith [inv_pos.2 (one_pos.trans_le one)]

end VariableDensity
