import LinearLength.Scheme.Decryption.OneBlock
import LinearLength.Scheme.Security.OneBlock

/-!
# The equation that an attacker keeps from one block

The attacker keeps only the equation of the side `s₀`. Its coefficients `1`, `r₀` and `r'₁` are uniform up to scaling,
so a random multiple of it is an equation of 3LIN. Nothing is sent for an unusable block, and there the attacker fills
in a uniform right-hand side. Here `A` and `x` are the values of the two secrets at the fifteen places of the block.
-/

noncomputable section

namespace LinearLength

variable {K : Type} [Field K] [Fintype K] {η : ℝ}

/-- The three places of the equation of the side `s₀`. -/
def sidePlaces : Fin 3 ↪ Fin 15 := ⟨lineTriple (.inl 0), by decide⟩

/-- A random multiple of the equation of the side `s₀`, with the right-hand side `y`. -/
def sideEquation (key : Fin 6 → KeyEntry K) (y : K) : Law (Equation K) :=
  (nonzero K).map fun c => scaled c ((key 0).r, (key 1).r', y)

open Classical in
/-- What the attacker does with the key and the ciphertext of a block. -/
def keepSide : BlockView K → Law (Equation K) := fun (key, y) =>
  if Usable key then sideEquation key (y (.inl 0)) else (unif K).bind (sideEquation key)

/-- The attacker's equation, if the key has the noise rate `η` and the ciphertext has the noise rate `η'`. -/
def attackersEquation (η η' : ℝ) (x A : Fin 15 → K) : Law (Equation K) :=
  (blockEquations cornerTriple η A).bind fun key => (withCiphertext η' x key).bind keepSide

/-- To the attacker, an unusable block is one whose noise rate is `1`. -/
theorem withCiphertext_bind_keepSide (η : ℝ) (x : Fin 15 → K) (key : Fin 6 → KeyEntry K) [Decidable (Usable key)] :
    (withCiphertext η x key).bind keepSide =
      (corrupt (if Usable key then η else 1) (lineValue key x (.inl 0))).bind (sideEquation key) := by
  by_cases usable : Usable key
  · rw [ite_eq_left usable, ← Law.pi_map_apply (fun l => corrupt η (lineValue key x l)) (.inl 0)]
    simp only [withCiphertext, encryptBlock, keepSide, usable, ite_true, Law.map_bind]
  · simp [withCiphertext, keepSide, usable]

/-! ## An encryption of `1` -/

/-- Whatever the secret key is, `r₀` and `r'₁` are independent and uniform. -/
theorem side_coefficients_uniform (η : ℝ) (A : Fin 15 → K) :
    (blockEquations cornerTriple η A).map (fun key : Fin 6 → KeyEntry K => ((key 0).r, (key 1).r')) =
      (nonzero K).prod (nonzero K) := by
  let entry (i : Fin 6) : Law (KeyEntry K) := monicEquation η (A ∘ cornerTriple i)
  have independent : (Law.pi entry).map (fun key => (key 0, key 1)) = (entry 0).prod (entry 1) := by
    rw [Law.pi_finCons]
    exact congrArg (entry 0).prod (Law.pi_map_apply (fun i : Fin 5 => entry i.succ) 0)
  refine (congrArg (·.map fun ((r, _, _), (_, r', _)) => (r, r')) independent).trans ?_
  simp [entry, monicEquation, Law.prod, Law.bind_pure_comp]

/-- So if all blocks had the same noise rate, the attacker would have an equation of 3LIN. -/
theorem sideEquation_eq_noisyEquation (η η' : ℝ) (A x : Fin 15 → K) :
    ((blockEquations cornerTriple η A).bind fun key =>
      (corrupt η' (lineValue key x (.inl 0))).bind (sideEquation key)) =
        noisyEquation (nonzero K) η' (x ∘ sidePlaces) := by
  let equation : K × K → Law (Equation K) := fun (r, r') => do
    let y ← corrupt η' (x (side 0) + r * x (corner 0) + r' * x (corner 1))
    (nonzero K).map fun c => scaled c (r, r', y)
  calc _ = ((nonzero K).prod (nonzero K)).bind equation := congrArg (·.bind equation) (side_coefficients_uniform η A)
    _ = (nonzero K).bind fun c => (monicEquation η' (x ∘ sidePlaces)).map (scaled c) :=
        (monicEquation η' (x ∘ sidePlaces)).bind_comm (nonzero K) fun monic c => .pure (scaled c monic)
    _ = _ := (noisyEquation_eq_scaled ..).symm

/-- An encryption of `1` gives the attacker a random equation. -/
theorem attackersEquation_one (η : ℝ) (x A : Fin 15 → K) : attackersEquation η 1 x A = randomEquation (nonzero K) := by
  classical
  simp only [attackersEquation, withCiphertext_bind_keepSide, ite_self]
  rw [sideEquation_eq_noisyEquation, noisyEquation_one]

/-! ## An encryption of `0` -/

/-- A block is rarely unusable, because each `b` is uniform whether or not it is corrupted. -/
theorem pr_unusable_le (nonneg : 0 ≤ η) (le_one : η ≤ 1) :
    ((unif (Fin 15 → K)).bind (blockEquations cornerTriple η)).pr (¬Usable ·) ≤ 6 / Fintype.card K := by
  classical
  let IsZero (i : Fin 6) (key : Fin 6 → KeyEntry K) : Prop := (key i).b = 0
  have given_value (b : K) :
      (corrupt η b).pr (· = 0) = η * (1 / Fintype.card K) + (1 - η) * if b = 0 then 1 else 0 := by
    by_cases zero : b = 0 <;> simp [corrupt_eq, ex_coin nonneg le_one, pr_unif_eq, zero]
  have given_secret (A : Fin 15 → K) (i : Fin 6) :
      (blockEquations cornerTriple η A).pr (IsZero i) = η * (1 / Fintype.card K) + (1 - η) * zeroChance A i :=
    calc _ = ((nonzero K).prod (nonzero K)).ex fun r => (corrupt η (cornerValue A i r.1 r.2)).pr (· = 0) :=
          Law.pr_pi_apply (fun i => monicEquation η (A ∘ cornerTriple i)) i (KeyEntry.b · = 0)
      _ = _ := by simp only [given_value, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, zeroChance]
  have chance (i : Fin 6) :
      ((unif (Fin 15 → K)).bind (blockEquations cornerTriple η)).pr (IsZero i) = 1 / Fintype.card K := by
    simp only [Law.pr_bind, given_secret, Law.ex_add, Law.ex_const, Law.ex_const_mul, ex_zeroChance]
    ring
  simpa [Usable, IsZero, div_eq_mul_inv] using Law.pr_exists_le_card_mul_const _ fun i => (chance i).le

/-- The sender's secret satisfies the equation of the side, unless its right-hand side is corrupted. -/
theorem pr_sideEquation_wrong (nonneg : 0 ≤ η) (x : Fin 15 → K) (key : Fin 6 → KeyEntry K) :
    ((corrupt η (lineValue key x (.inl 0))).bind (sideEquation key)).pr
      (fun y => y.2 ≠ ∑ i, y.1 i * x (sidePlaces i)) ≤ η := by
  have correct (c : K) :
      c * lineValue key x (.inl 0) = ∑ i, ![c, c * (key 0).r, c * (key 1).r'] i * x (sidePlaces i) := by
    simp [lineValue, sidePlaces, lineTriple, Fin.sum_univ_three, mul_add, mul_assoc]
  refine (Law.ex_comm (corrupt η _) (nonzero K) _).trans_le (Law.ex_le_const _ fun c => ?_)
  exact (Law.pr_mono _ fun y => mt fun same => same ▸ correct c).trans (pr_corrupt_ne nonneg _)

/-- An encryption of `0` gives the attacker a correct equation, unless it is corrupted or the block is unusable. -/
theorem pr_attackersEquation_wrong (nonneg : 0 ≤ η) (le_one : η ≤ 1) (x : Fin 15 → K) :
    ((unif _).bind (attackersEquation η η x)).pr (fun y => y.2 ≠ ∑ i, y.1 i * x (sidePlaces i)) ≤
      η + 6 / Fintype.card K := by
  classical
  unfold attackersEquation
  rw [← Law.bind_bind, Law.pr_bind]
  refine (Law.ex_le_add_pr _ nonneg (fun _ => Law.pr_le_one ..) fun key usable => ?_).trans
    (add_le_add le_rfl (pr_unusable_le nonneg le_one))
  rw [withCiphertext_bind_keepSide, ite_eq_left (not_not.1 usable)]
  exact pr_sideEquation_wrong nonneg x key

end LinearLength
