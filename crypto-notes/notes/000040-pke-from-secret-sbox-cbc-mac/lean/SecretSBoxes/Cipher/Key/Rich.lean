import SecretSBoxes.Cipher.Key.Equations

/-!
# Sets of encryptions that reveal a key

Two plaintexts whose ciphertexts share a column agree at the `K` middle S-boxes that feed this column, which gives
equations for the first layer. In the same way, two plaintexts that share a diagonal give equations for the last layer.
A set of encryptions is *rich* if these equations imply all the others, and if it shows every entry of every middle S-box.
The whole codebook is rich.
-/

noncomputable section
namespace SecretSBoxes.Cipher

variable {K w : ℕ}

/-- A plaintext with a ciphertext. -/
abbrev Pair (K w : ℕ) : Type := Block K w × Block K w

/-- Diagonal `k` of the plaintext. -/
def Pair.diagonal (k : Fin K) (p : Pair K w) : Column K w := shiftRows p.1 k

/-- Column `k` of the ciphertext. -/
def Pair.column (k : Fin K) (p : Pair K w) : Column K w := p.2 k

/-- Two known pairs agree on the side `far`, and show `a` and `a'` on the side `near`. -/
def Collide (known : Pair K w → Prop) (near far : Pair K w → Column K w) (a a' : Column K w) : Prop :=
  ∃ p p', known p ∧ known p' ∧ near p = a ∧ near p' = a' ∧ far p = far p'

/-- The known pairs are rich at the middle S-box that links diagonal `k + i` to column `k`. -/
structure RichAt (Λ : Mixing K w) (S : Key K w) (known : Pair K w → Prop) (k i : Fin K) : Prop where
  first : Spans (middleInputs Λ S (k + i) · i) (Collide known (Pair.diagonal (k + i)) (Pair.column k))
  last : Spans (middleOutputs Λ S k · i) (Collide known (Pair.column k) (Pair.diagonal (k + i)))
  middle : ∀ v, ∃ p, known p ∧ middleInputs Λ S (k + i) (Pair.diagonal (k + i) p) i = v

theorem codebook_rich (Λ : Mixing K w) (S : Key K w) (k i : Fin K) :
    RichAt Λ S (fun p => encrypt Λ S p.1 = p.2) k i := by
  -- Any diagonal and column that satisfy their link occur together.
  have occur {a b} (link : S 1 (k + i) i (middleInputs Λ S (k + i) a i) = middleOutputs Λ S k b i) :
      ∃ p : Pair K w, encrypt Λ S p.1 = p.2 ∧ Pair.diagonal (k + i) p = a ∧ Pair.column k p = b := by
    have := one_pos.trans_le (one_le_N w)
    obtain ⟨x, both⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_eq (by positivity) (pr_diagonal_and_column Λ S k i link).symm)
    exact ⟨(x, encrypt Λ S x), rfl, both⟩
  have onto (f : Column K w ≃ Column K w) (v : Word w) : ∃ a, f a i = v :=
    ⟨f.symm fun _ => v, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨fun t solves a a' same => solves a a' ?_, fun t solves b b' same => solves b b' ?_, fun v => ?_⟩
  · obtain ⟨b, link⟩ := onto (middleOutputs Λ S k) (S 1 (k + i) i (middleInputs Λ S (k + i) a i))
    obtain ⟨p, genuine, near, far⟩ := occur link.symm
    obtain ⟨p', genuine', near', far'⟩ := occur (link.trans (congrArg _ same)).symm
    exact ⟨p, p', genuine, genuine', near, near', far.trans far'.symm⟩
  · obtain ⟨a, link⟩ := onto (middleInputs Λ S (k + i)) ((S 1 (k + i) i).symm (middleOutputs Λ S k b i))
    rw [Equiv.eq_symm_apply] at link
    obtain ⟨p, genuine, far, near⟩ := occur link
    obtain ⟨p', genuine', far', near'⟩ := occur (link.trans same)
    exact ⟨p, p', genuine, genuine', near, near', far.trans far'.symm⟩
  · obtain ⟨a, rfl⟩ := onto (middleInputs Λ S (k + i)) v
    obtain ⟨b, link⟩ := onto (middleOutputs Λ S k) (S 1 (k + i) i (middleInputs Λ S (k + i) a i))
    obtain ⟨p, genuine, rfl, -⟩ := occur link.symm
    exact ⟨p, genuine, rfl⟩

end SecretSBoxes.Cipher
