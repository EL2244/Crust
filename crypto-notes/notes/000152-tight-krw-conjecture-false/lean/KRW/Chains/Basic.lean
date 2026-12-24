import KRW.Encryption.Scheme

/-!
# Chains (Definition 10.1 and Lemma 10.2)

In a consistent chain each ciphertext encrypts the running total of the shares, so the last one encrypts the value of the chain.
Consistency is an AND of `N` small conditions, and can be checked in depth about `log N`.
-/

noncomputable section

namespace KRW.Chain

open Complexity Finset Measure

variable {N l t : ℕ} {M : Measure}

/-- A share of a key and a plaintext. -/
abbrev Share (l t : ℕ) : Type := Matrix (Fin t) (Fin l) F2 × F2

/-- For fixed `Y`, the matrix `R Y + μ I` is linear in the key and the plaintext. -/
def mask (Y : Matrix (Fin l) (Fin t) F2) (s : Share l t) : Matrix (Fin t) (Fin t) F2 := s.1 * Y + s.2 • 1

@[simp] theorem mask_zero (Y : Matrix (Fin l) (Fin t) F2) : mask Y 0 = 0 := by simp [mask]

theorem mask_add (Y : Matrix (Fin l) (Fin t) F2) (s s' : Share l t) : mask Y (s + s') = mask Y s + mask Y s' := by
  simp only [mask, Prod.fst_add, Prod.snd_add, Matrix.add_mul, add_smul]
  abel

theorem partialSum_last (σ : Fin N → Share l t) : Fin.partialSum σ (Fin.last N) = ∑ k, σ k := by
  simp [Fin.partialSum, List.take_of_length_le, List.sum_ofFn]

theorem partialSum_add_single (σ : Fin N → Share l t) (j : Fin N) (s : Share l t) (i : Fin (N + 1)) :
    Fin.partialSum (σ + Pi.single j s) i = Fin.partialSum σ i + if j.val < i.val then s else 0 := by
  simp [Fin.partialSum, List.sum_take_ofFn, sum_add_distrib, Pi.single_apply]

def shares (x : ChainBit N l t → Bool) (i : Fin N) : Share l t := (R x i, ν x i)

/-- The conditions between neighbours say that every ciphertext encrypts its running total. -/
theorem consistent_iff {x : ChainBit N l t → Bool} :
    Consistent x ↔ ∀ i : Fin (N + 1), Z x i = mask (Y x) (Fin.partialSum (shares x) i) := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · induction i using Fin.induction with
    | zero => simp [Z]
    | succ i ih => rw [h i, ih, Fin.partialSum_succ, mask_add, add_assoc]; rfl
  · rw [h, h, Fin.partialSum_succ, mask_add, add_assoc]; rfl

/-- The key of a chain is a parity of `N` shares. -/
def key (x : ChainBit N l t → Bool) : Matrix (Fin t) (Fin l) F2 := ∑ i, R x i

def lastCiphertext (x : ChainBit N l t → Bool) : Ciphertext (Fin l) (Fin t) := (Y x, Z x (Fin.last N))

theorem Consistent.chain_eq {x : ChainBit N l t → Bool} (h : Consistent x) : chain N l t x = decide (∑ i, ν x i = 1) := by
  simp [chain, h]

theorem chain_eq_false {x : ChainBit N l t → Bool} (h : ¬ Consistent x) : chain N l t x = false := by simp [chain, h]

/-- The last ciphertext of a consistent chain encrypts its value. -/
theorem Consistent.encrypts {x : ChainBit N l t → Bool} (h : Consistent x) :
    Encrypts (key x) (lastCiphertext x) (toF2 (chain N l t x)) := by
  refine (consistent_iff.1 h (Fin.last N)).trans ?_
  rw [h.chain_eq, toF2_decide, partialSum_last, mask, Prod.fst_sum, Prod.snd_sum]
  rfl

/-! ## Making a chain -/

/-- The input with the given parts. -/
def assemble (Y : Matrix (Fin l) (Fin t) F2) (σ : Fin N → Share l t) (Z : Fin N → Matrix (Fin t) (Fin t) F2) :
    ChainBit N l t → Bool
  | .Y a c => Y a c = 1
  | .R i r a => (σ i).1 r a = 1
  | .ν i => (σ i).2 = 1
  | .Z i r c => Z i r c = 1

/-- The consistent chain with the given shares. -/
def ofShares (Y : Matrix (Fin l) (Fin t) F2) (σ : Fin N → Share l t) : ChainBit N l t → Bool :=
  assemble Y σ fun i => mask Y (Fin.partialSum σ i.succ)

theorem chain_ofShares (Y₀ : Matrix (Fin l) (Fin t) F2) (σ : Fin N → Share l t) :
    chain N l t (ofShares Y₀ σ) = decide ((∑ i, σ i).2 = 1) := by
  have hY : Y (ofShares Y₀ σ) = Y₀ := Matrix.ext fun _ _ => toF2_decide _
  have hν (i : Fin N) : ν (ofShares Y₀ σ) i = (σ i).2 := toF2_decide _
  have hσ : shares (ofShares Y₀ σ) = σ := funext fun i => Prod.ext (Matrix.ext fun _ _ => toF2_decide _) (hν i)
  have consistent : Consistent (ofShares Y₀ σ) := by
    rw [consistent_iff, hY, hσ]
    exact Fin.cases (by simp [Z]) fun i => Matrix.ext fun _ _ => toF2_decide _
  simp only [consistent.chain_eq, hν, Prod.snd_sum]

theorem nonConstant (hN : 1 ≤ N) : (chain N l t).NonConstant :=
  ⟨ofShares 0 (Pi.single ⟨0, hN⟩ (0, 1)), ofShares 0 0, by simp [chain_ofShares]⟩

/-- **Lemma 10.2(a).** -/
theorem card_le (hN : 1 ≤ N) (hl : 1 ≤ l) (ht : 2 * l ≤ t) : Fintype.card (ChainBit N l t) ≤ N * (3 * t ^ 2) := by
  have link : l * t + (t * l + (1 + t * t)) ≤ 3 * t ^ 2 := by
    linarith [Nat.mul_le_mul_right t ht, Nat.mul_le_mul (show 1 ≤ t by omega) (show 1 ≤ t by omega)]
  calc Fintype.card (ChainBit N l t) = l * t + (N * (t * l) + (N + N * (t * t))) := by
        simpa using (Fintype.card_congr (proxy_equiv% (ChainBit N l t))).symm
    _ ≤ N * (3 * t ^ 2) := by linarith [Nat.mul_le_mul_left N link, Nat.mul_le_mul_right (l * t) hN]

/-! ## Checking a chain, and finding its key -/

theorem isProj_bit (v : ChainBit N l t) : IsProj fun x : ChainBit N l t → Bool => toF2 (x v) := isProj_toF2 (.apply v)

theorem isProj_Y : IsProj fun x : ChainBit N l t → Bool => Y x := isProj_matrix fun _ _ => isProj_bit _

theorem isProj_R (i : Fin N) : IsProj fun x : ChainBit N l t → Bool => R x i := isProj_matrix fun _ _ => isProj_bit _

theorem isProj_Z (i : Fin (N + 1)) : IsProj fun x : ChainBit N l t → Bool => Z x i :=
  Fin.cases (.const 0) (fun _ => isProj_matrix fun _ _ => isProj_bit _) i

theorem isProj_lastCiphertext : IsProj (lastCiphertext (N := N) (l := l) (t := t)) := isProj_Y.prodMk (isProj_Z _)

/-- A chain is checked with an AND, in depth about `log N`. -/
theorem decides_consistent (ht : 2 ≤ t) (hl : l ≤ t) : M.Decides (lg N + 15 * lg t) (Consistent (N := N) (l := l) (t := t)) := by
  have one := one_le_lg ht
  have link (i : Fin N) : M.Decides (4 * lg t + 10) fun x : ChainBit N l t → Bool =>
      Z x i.succ = Z x i.castSucc + R x i * Y x + ν x i • 1 := by
    have product := Computes.matMul (M := M) (b := lg t) (by simpa using lg_mono hl) (.proj (isProj_R (l := l) (t := t) i))
      (.proj isProj_Y)
    have diagonal := (Computes.proj (M := M) (isProj_bit (.ν i : ChainBit N l t))).smul
      (.const le_rfl (1 : Matrix (Fin t) (Fin t) F2))
    have right := (((Computes.proj (isProj_Z i.castSucc)).mono product.nonneg).add product).add (diagonal.mono (by linarith))
    exact (Decides.eq (b := lg t + lg t) (by simpa using lg_mul_le t t)
      ((Computes.proj (isProj_Z i.succ)).mono right.nonneg) right).mono (by linarith)
  exact (Decides.all (b := lg N) (by linarith) (by simp) link).mono (by linarith)

/-- **Lemma 10.2(b).** -/
theorem _root_.KRW.chain_is_quick_to_check : ChainIsQuickToCheck :=
  ⟨15, fun _ _ _ ht hl => (of_le_iff (M := .depth)).2 (by simpa using decides_consistent ht hl)⟩

/-- Its key takes twice as long. -/
theorem computes_key : M.Computes (2 * lg N + 2) (key (N := N) (l := l) (t := t)) :=
  (Computes.sum (s := univ) (b := lg N) le_rfl (by simp) fun i _ => .proj (isProj_R i)).mono (by linarith)

end KRW.Chain
