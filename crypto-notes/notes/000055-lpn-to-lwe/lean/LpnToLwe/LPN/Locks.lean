import LpnToLwe.Basic.Instances
import LpnToLwe.Circuits.Reader
import Shared.Complexity.Circuit.Majority
import Shared.Probability.RandomLinear

/-!
# Encryption under a linear condition

Section 9.3. From LPN samples with an unknown secret `y`, a bit can be encrypted so that `y` decrypts it if
`f(y) = v`, and so that it is erased otherwise. One adds a random combination of the equations `f(y) = v` to a sample.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

/-- What the reduction needs of an encryption of keys under conditions on the secret `y`. -/
structure Locks (S : ℕ) (ε δ : ℝ) {k : ℕ} {In Key Ct : Type} [Fintype In] [Bits Ct] [Finite Ct] [Nonempty Ct]
    (cond : In → Str k → Prop) (decrypt : Str k → Ct → Key) where
  encrypt : Str k → In → Key → Law Ct
  erases : ∀ y ν key, ¬cond ν y → encrypt y ν key = unif Ct
  opens : ∀ y ν key, ((encrypt y ν key).pr fun c => cond ν y ∧ decrypt y c ≠ key) ≤ δ
  looksUniform : ∀ keys : In → Key,
    BitsLookUniform S ε ((unif (Str k)).bind fun y => Law.pi fun ν => encrypt y ν (keys ν))

variable {k w t m S : ℕ} {η ε : ℝ} {f : Fin k → Str w} {v : Str w} {y : Str k} {μ : F2}

/-- One LPN sample. -/
def lpnSample (η : ℝ) (y : Str k) : Law (Str k × F2) :=
  ((bernoulliBit η).prod (unif (Str k))).map fun p => (p.2, p.2 ⬝ᵥ y + p.1)

/-- What is added to a sample to encrypt `μ` under the condition `f(y) = v`. It does not depend on `y`. -/
def lock (f : Fin k → Str w) (v : Str w) (μ : F2) : Law (Str k × F2) :=
  law fun ζ : Str w => (fun r => ζ ⬝ᵥ f r, ζ ⬝ᵥ v + μ)

/-- The owner of `y` sees `μ`, plus the error, plus a random combination of the equations that `y` violates. -/
theorem ex_lock_add_lpnSample (φ : Str k × F2 → ℝ) : (lock f v μ + lpnSample η y).ex φ =
    (unif (Str w)).ex fun ζ => (bernoulliBit η).ex fun e => (unif (Str k)).ex fun a =>
      φ (a, a ⬝ᵥ y + (μ + e) + ζ ⬝ᵥ (v - linearMap f y)) := by
  simp only [lock, lpnSample, ex_add_law, ex_law, Law.ex_map, Law.ex_prod]
  refine Law.ex_congr _ fun ζ => Law.ex_congr _ fun e => ?_
  conv_rhs => rw [← ex_unif_comp (law_add_left fun r => ζ ⬝ᵥ f r)]
  refine Law.ex_congr _ fun a => congrArg φ (Prod.ext rfl ?_)
  have : (fun r => ζ ⬝ᵥ f r) ⬝ᵥ y = ζ ⬝ᵥ linearMap f y := by
    rw [linearMap, dotProduct_sum]
    exact sum_congr rfl fun r _ => by rw [dotProduct_smul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  simp only [Prod.snd_add, add_dotProduct, dotProduct_sub, this]
  ring

/-- **Lemma 9.3**, first half. If the condition fails, the ciphertext is uniform even given `y`. -/
theorem lock_erases (h : linearMap f y ≠ v) : lock f v μ + lpnSample η y = unif _ := by
  have coin : (law fun ζ : Str w => ζ ⬝ᵥ (v - linearMap f y)) = unif F2 := law_dotProduct_left (sub_ne_zero.2 h.symm)
  ext φ
  rw [ex_lock_add_lpnSample, Law.ex_comm, ex_unif_pair]
  refine (Law.ex_congr _ fun e => ?_).trans (Law.ex_const _ _)
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun a =>
    ex_unif_comp ((law_comp coin _).trans (law_add_left (a ⬝ᵥ y + (μ + e)))) fun z => φ (a, z)

/-- Decrypt the repetitions of a bit and take the majority. -/
def majorityDecrypt (y : Str k) (c : Fin t → Str k × F2) : F2 := majority fun i => (c i).2 + (c i).1 ⬝ᵥ y

/-- **Lemma 9.3**, second half. If the condition holds, the majority is right. -/
theorem lock_opens (h0 : 0 ≤ η) (h1 : η ≤ 1 / 16) (h : linearMap f y = v) :
    ((lock f v μ + lpnSample η y).iid (Fin t)).pr (majorityDecrypt y · ≠ μ) ≤ (1 / 2) ^ t := by
  -- Markov's inequality, with the score 4 for a wrong bit and 1/4 for a right one.
  let score (s : Str k × F2) : ℝ := (if s.2 + s.1 ⬝ᵥ y = μ + 1 then 16 else 1) / 4
  have nonneg (s) : 0 ≤ score s := by simp only [score]; split_ifs <;> norm_num
  have mean : (lock f v μ + lpnSample η y).ex score ≤ 1 / 2 := by
    have cancel : ∀ a b : F2, a + b + a = b := by decide
    simp only [ex_lock_add_lpnSample, score, h, sub_self, dotProduct_zero, add_zero, cancel, Law.ex_const,
      ex_bernoulliBit h0 (by linarith)]
    norm_num
    linarith
  calc _ ≤ ((lock f v μ + lpnSample η y).iid (Fin t)).ex fun c => ∏ i, score (c i) :=
        Law.pr_le_ex _ (fun _ => prod_nonneg fun _ _ => nonneg _) fun c wrong => ?_
    _ ≤ _ := by
      rw [Law.ex_pi_prod _ fun _ => score, prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) mean t
  have half : t ≤ 2 * #{i | (c i).2 + (c i).1 ⬝ᵥ y = μ + 1} := by
    have total := card_filter_add_card_filter_not (s := univ) fun i => (c i).2 + (c i).1 ⬝ᵥ y = μ
    have outvoted := card_le_of_majority_ne wrong
    simp only [show ∀ a b : F2, ¬a = b ↔ a = b + 1 by decide, card_univ, Fintype.card_fin] at total outvoted
    omega
  simp only [score, prod_div_distrib, prod_ite, prod_const, one_pow, mul_one, card_univ, Fintype.card_fin]
  rw [one_le_div (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) half

/-- Without `y`, LPN samples look uniform, and so do their sums with anything independent. -/
theorem HardLPN.shifted {In Bit : Type} [Fintype In] [Fintype Bit] (h : HardLPN S ε k m η)
    (samples : Fintype.card In * Fintype.card Bit * t ≤ m) (shifts : Law (In → Bit → Fin t → Str k × F2)) :
    BitsLookUniform S ε (shifts + (unif (Str k)).bind fun y => (((lpnSample η y).iid (Fin t)).iid Bit).iid In) := by
  let sort : Matrix ((In × Bit) × Fin t) (Fin k) F2 × ((In × Bit) × Fin t → F2) ≃ (In → Bit → Fin t → Str k × F2) :=
    ⟨fun q ν b i => (q.1 ((ν, b), i), q.2 ((ν, b), i)),
      fun c => (fun r => (c r.1.1 r.1.2 r.2).1, fun r => (c r.1.1 r.1.2 r.2).2), fun _ => rfl, fun _ => rfl⟩
  have sorted (y : Str k) : (((lpnSample η y).iid (Fin t)).iid Bit).iid In =
      (bernoulliBits _ η).bind fun e => law fun A : Matrix _ (Fin k) F2 => sort (A, A *ᵥ y + e) := by
    calc _ = ((lpnSample η y).iid ((In × Bit) × Fin t)).map fun s ν b i => s ((ν, b), i) := by
          simp only [Law.iid, Law.pi_uncurry, Law.map_map]; rfl
      _ = _ := by rw [Law.iid, lpnSample, Law.pi_map, Law.pi_prod, ← unif_pi]; rfl
  intro X _ g hg
  have entry (i : Idx (Matrix ((In × Bit) × Fin t) (Fin k) F2 × ((In × Bit) × Fin t → F2))) :=
    affineIn.of_bit (X := X) (Set.mem_range_self (f := bit) i)
  have each (s : In → Bit → Fin t → Str k × F2) := h ((In × Bit) × Fin t) (by simpa using samples) X
    (fun q => g (s + sort q)) <| affineIn.comp hg _ <| by
      rintro _ ⟨⟨ν, b, i, ⟨c, _⟩ | _⟩, rfl⟩ u
      · exact entry (.inl ⟨((ν, b), i), c, ()⟩) fun β => u ((s ν b i).1 c + β)
      · exact entry (.inr ⟨((ν, b), i), ()⟩) fun β => u ((s ν b i).2 + β)
  refine (AffIndist.bind shifts each).congr (by simp only [sorted]; rfl) ?_
  exact (shifts.bind_congr fun s => (law_equiv sort fun c => g (s + c)).trans (law_comp (law_add_left s) g)).trans
    (Law.bind_const _ _)

/-- Encrypt each bit of a key `t` times. -/
def HardLPN.locks {In : Type} [Fintype In] {d b : ℕ} (h : HardLPN S ε k m η) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 16)
    (samples : Fintype.card In * (d * b) * t ≤ m) (f : In → Fin k → Str w) (v : In → Str w) :
    Locks S ε (d * b * (1 / 2) ^ t) (fun ν y => linearMap (f ν) y = v ν)
      fun y (c : Fin d × Fin b → Fin t → Str k × F2) l i => majorityDecrypt y (c (l, i)) where
  encrypt y ν key := Law.pi fun p => (lock (f ν) (v ν) (key p.1 p.2) + lpnSample η y).iid (Fin t)
  erases y ν key fails := by simp only [lock_erases fails, ← unif_pi]
  opens y ν key := by
    by_cases holds : linearMap (f ν) y = v ν
    · let bit (p : Fin d × Fin b) := (lock (f ν) (v ν) (key p.1 p.2) + lpnSample η y).iid (Fin t)
      have each (p : Fin d × Fin b) :=
        (Law.pr_pi_apply bit p (majorityDecrypt y · ≠ key p.1 p.2)).trans_le (lock_opens (t := t) h0 h1 holds)
      refine le_trans ?_ (((Law.pi bit).pr_exists_le_card_mul_const each).trans (by simp))
      exact Law.pr_mono _ fun c wrong => by simpa [funext_iff] using wrong.2
    · simp only [holds, false_and, Law.pr_false]; positivity
  looksUniform keys := by
    convert h.shifted (In := In) (Bit := Fin d × Fin b) (t := t) (by simpa using samples)
      (Law.pi fun ν => Law.pi fun p => (lock (f ν) (v ν) (keys ν p.1 p.2)).iid (Fin t)) using 1
    simp only [add_bind_law, Law.iid, pi_add_law]

end LpnToLwe
