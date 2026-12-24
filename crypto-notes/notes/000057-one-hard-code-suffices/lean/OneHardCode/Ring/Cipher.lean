import OneHardCode.Ring.Programs
import OneHardCode.Ring.Exponents

/-!
# Many sparse vectors under one short key

The addresses of the ones are masked by a syndrome of a long code with few errors, and the positions of those errors are encrypted
under the short key. To decrypt, a program recovers the positions by formulas and looks up the columns. The paper uses public-key
encryption here to make the message long; the long code does the same.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

/-- One key encrypts a vector of weight `u` for each name. One program, of size `2 ^ a` and cost `2 ^ c`, decrypts any of them. -/
def SparseCipher (Name D K : Type) [Fintype D] (u a c : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (decrypt : P × (K → F2) → D → F2), Program decrypt (2 ^ a) (2 ^ c) ∧
    (∀ x, Sparse u (decrypt x)) ∧
    Hides ε fun (e : Name → D → F2) (text : Name → P) => ∃ key, ∀ n, Sparse u (e n) → decrypt (text n, key) = e n

variable {Name D K : Type} [Fintype D] {a a' c c' k ℓ m n r u w : ℕ} {ε ε' : ℝ}

theorem SparseCipher.mono (h : SparseCipher Name D K u a c ε) (ha : a ≤ a') (hc : c ≤ c') (hε : ε ≤ ε') :
    SparseCipher Name D K u a' c' ε' :=
  let ⟨P, group, decrypt, program, sparse, hides⟩ := h
  ⟨P, group, decrypt, program.mono (Nat.pow_le_pow_right two_pos ha) (Nat.pow_le_pow_right two_pos hc), sparse, hides.mono hε⟩

/-- A sparse vector is described by the addresses of its ones. -/
theorem exists_addresses (D : Type) [Fintype D] (fits : card D < 2 ^ a) :
    ∃ read : Str a → Option D, ∀ u (e : D → F2),
      ∃ address : Fin u → Str a, Sparse u e → ∑ i, (read (address i)).elim 0 unit = e := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := Option D) (β := Str a) (by simpa using fits)
  obtain ⟨read, inverse⟩ := name.injective.hasLeftInverse
  refine ⟨read, fun u e => ?_⟩
  by_cases h : Sparse u e
  · obtain ⟨σ, hσ⟩ := exists_positions (sparse_iff.1 h)
    exact ⟨fun i => name (σ i), fun _ => by simp only [inverse _, ← hσ, codeword_units]⟩
  · exact ⟨0, fun sparse => (h sparse).elim⟩

/-- One key encrypts a string of bits, indexed by `I`, for each name. A program of size `2 ^ a` and cost `2 ^ c` decrypts each bit.
This is the paper's condition (Short-key) for long messages. -/
def LongCipher (Name I K : Type) (a c : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (decrypt : I → P × (K → F2) → F2), (∀ i, Bit (decrypt i) (2 ^ a) (2 ^ c)) ∧
    Hides ε fun (message : Name → I → F2) (text : Name → P) => ∃ key, ∀ n i, decrypt i (text n, key) = message n i

/-- **Long messages.** Mask the message by a syndrome of the long code, and encrypt only the `w` positions of its errors. -/
theorem longCipher (I : Type) [Fintype Name] [Fintype I] (cipher : FormulaCipher k ℓ m ε) (code : Masks n r w ε)
    (length : n < 2 ^ a) (checks : card Name * card I ≤ r) (message : w * a ≤ ℓ)
    (hk : k ≤ 2 ^ c) (hm : m ≤ 2 ^ c) (hw : w ≤ 2 ^ c) (ha : a ≤ 2 ^ c) :
    LongCipher Name I (Fin k) (a + 3 * c + 40) (4 * c + 40) (ε + ε) := by
  obtain ⟨P, decrypt, formula, hides⟩ := cipher
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le (α := Fin w × Fin a) (β := Fin ℓ) (by simpa using message)
  have positions : Hides ε fun (σ : Fin w → Str a) (text : P) => ∃ key, ∀ j b, decrypt (slot (j, b)) (text, key) = σ j b :=
    hides.comap (fun σ => Function.extend slot (fun q => σ q.1 q.2) 0) fun σ _ =>
      Exists.imp fun _ h j b => (h _).trans (slot.injective.extend_apply _ _ _)
  have masked := code.columns (Name → I → F2) (by simpa using checks) (Str a) (by simpa using length)
  -- A text holds the encrypted positions, the columns of the code, and the masked message.
  refine ⟨P × (Str a → I → F2) × (I → F2), inferInstance,
    fun i x => x.1.2.2 i + ∑ j, x.1.2.1 (fun b => decrypt (slot (j, b)) (x.1.1, x.2)) i, fun i => ?_, ?_⟩
  · have position (j b) := Program.read_part (Bit.of_formula (formula (slot (j, b))))
      fun p : P × (Str a → I → F2) × (I → F2) => p.1
    have column (j) := Program.select (P := P × (Str a → I → F2) × (I → F2))
      (address := fun x b => decrypt (slot (j, b)) (x.1.1, x.2)) (position j) fun v =>
        Bit.read (.data (a := fun p : P × (Str a → I → F2) × (I → F2) => p.2.1 v i) (by affine))
    refine ((Bit.read (.data (a := fun p : P × (Str a → I → F2) × (I → F2) => p.2.2 i) (by affine))).add (.sum column)).mono ?_ ?_
    all_goals simp only [card_fin]; count_bits
  · refine (masked.seq positions).map id (fun p n => (p.2, fun v => p.1.1 v n, p.1.2 n)) ?_
    rintro message p ⟨σ, unmasks, key, opens⟩
    exact ⟨key, fun n i => by simpa only [opens, Pi.add_apply, Finset.sum_apply, id] using (congrArg (· n i) unmasks).symm⟩

/-- **Unit vectors from decrypted bits** (Lemma 15.12). Decrypt the address of each one, and branch on its bits. -/
theorem LongCipher.sparse [Nonempty D] (h : LongCipher Name (Fin u × Fin a) K a' c' ε) (fits : card D < 2 ^ a)
    (hu : u ≤ 2 ^ c) (ha : a ≤ 2 ^ c) : SparseCipher Name D K u (a' + a + c + 20) (c' + 2 * c + 20) ε := by
  obtain ⟨P, _, decrypt, bit, hides⟩ := h
  obtain ⟨read, exists_address⟩ := exists_addresses D fits
  choose address describes using exists_address u
  have vector (o : Option D) : Program (fun _ : P × (K → F2) => o.elim 0 unit) 1 1 := by
    cases o
    exacts [(Program.read (.const 0) (Classical.arbitrary D)).congr (by simp), .output _]
  have one (i : Fin u) := Program.select (address := fun x b => decrypt (i, b) x) (fun b => bit (i, b)) fun v => vector (read v)
  refine ⟨P, inferInstance, fun x => ∑ i, (read fun b => decrypt (i, b) x).elim 0 unit, (Program.sum _ one).mono ?_ ?_,
    fun x => (SumOf.sum_univ fun i => sparse_option _).mono (by simp), ?_⟩
  · simp only [Finset.card_univ, card_fin]; count_bits
  · simp only [Finset.card_univ, card_fin]; count_bits
  · exact hides.comap (fun e n q => address (e n) q.1 q.2) fun e text => Exists.imp fun key opens n sparse => by
      simpa only [opens] using describes _ sparse

/-- A cipher for short messages and a long code with few errors give a cipher for many sparse vectors. -/
theorem sparseCipher [Fintype Name] [Nonempty D] (cipher : FormulaCipher k ℓ m ε) (code : Masks n r w ε)
    (length : n < 2 ^ a) (fits : card D < 2 ^ a) (checks : card Name * (u * a) ≤ r) (message : w * a ≤ ℓ)
    (hk : k ≤ 2 ^ c) (hm : m ≤ 2 ^ c) (hw : w ≤ 2 ^ c) (hu : u ≤ 2 ^ c) (ha : a ≤ 2 ^ c) (large : 100 ≤ c) (le : c ≤ a) :
    SparseCipher Name D (Fin k) u (7 * a) (7 * c) (ε + ε) :=
  ((longCipher (Fin u × Fin a) cipher code length (by simpa using checks) message hk hm hw ha).sparse fits hu ha).mono
    (by omega) (by omega) le_rfl

end OneHardCode.Planting
