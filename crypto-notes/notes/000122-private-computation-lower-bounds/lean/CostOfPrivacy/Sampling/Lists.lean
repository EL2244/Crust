import CostOfPrivacy.Sampling.Transcript
import CostOfPrivacy.Sampling.Covering

/-!
# Lists of records fill in a table (Section 2)

The description is a list of records for each party. The decoder looks for matches, and from each match reads off an
entry of the truth table. This is the last step for both two parties and many (Step 3 of Theorems 7.1 and 8.1).
-/

namespace CostOfPrivacy

open Finset

variable {k n : ℕ} {R : Type}

/-- The decoder: if records from the lists match, the value at their inputs is the XOR of their outputs. It knows the
correlation, but neither the function nor the protocol. -/
def decodeLists (D : Correlation k R) (L : Fin k → Finset (Record n R)) : Table (Inputs k n) := fun x b =>
  ∃ v, (∀ j, v j ∈ L j) ∧ Match D v ∧ inputs v = x ∧ ∑ j, (v j).output = b

/-- Some lists, at `n + ℓ + 2` bits for each record, give `saving` more entries of `f` than they take bits. -/
def ListsCompress (D : Correlation k R) (ℓ : ℕ) (saving : ℝ) (f : Fn k n) : Prop :=
  ∃ L, (∀ x b, decodeLists D L x b → b = f x) ∧
    ∑ j, (1 + #(L j) * (n + ℓ + 2) : ℝ) + saving ≤ #(filled (decodeLists D L))

theorem fraction_listsCompress [Finite R] (D : Correlation k R) {ℓ : ℕ} (short : Nat.card R ≤ 2 ^ ℓ) (saving : ℝ) :
    fraction (ListsCompress (n := n) D ℓ saving) ≤ 2 ^ (-saving) := by
  have record := ((isCode_bits (α := Str n) (b := n) (by simp)).prod
    ((isCode_bits short).prod (isCode_bits (α := Bit) (b := 1) (by simp)))).comp
    (g := fun r : Record n R => (r.input, r.dealt, r.output)) fun a b h => by simpa [Record.ext_iff] using h
  exact incompressible ((record.finset_const.mono (len' := fun s => 1 + #s * (n + ℓ + 2))
    fun s => le_of_eq (by push_cast; ring)).tuple k) (decodeLists D) saving

/-- **Plentiful matches that are spread out compress the function.** Here `P` is a distribution of matches, and we
draw about `t` records from each `Q j`. -/
theorem listsCompress_of_spread {D : Correlation k R} {f : Fn k n} {ℓ : ℕ} {saving M θ t : ℝ}
    (P : Law (Fin k → Record n R)) (Q : Fin k → Law (Record n R)) (hM : 0 < M) (hθ : 0 ≤ θ) (ht : 0 < t)
    (matched : ∀ v ∈ P.support, Match D v)
    (correct : ∀ v, (∀ j, v j ∈ (Q j).support) → Match D v → ∑ j, (v j).output = f (inputs v))
    (spread : ∀ v ∈ P.support, ∀ I,
      M * P.pr (fun v' => Agree I v v' ∧ inputs v' = inputs v) ≤ ∏ j ∈ I, θ * (Q j).mass (v j))
    (count : k * (1 + (t + 1) * (n + ℓ + 2)) + saving ≤ M / (θ / t + 1) ^ k) :
    ListsCompress D ℓ saving f := by
  classical
  have cover := covering_prod (P := P) (G := fun _ => True) (v := id) (z := inputs) (Q := Q) (θ := fun _ => θ)
    (t := fun _ => ⌈t⌉₊) hM (fun _ => hθ) (fun _ => Nat.ceil_pos.2 ht) fun v hv _ => spread v hv
  obtain ⟨L, sampled, many⟩ :=
    (lists Q fun _ => ⌈t⌉₊).exists_mem_ex_le fun L => #(covered P (fun _ => True) id inputs L)
  refine ⟨fun j => univ.image (L j), ?_, le_trans ?_ (count.trans ?_)⟩
  · rintro _ _ ⟨v, listed, hv, rfl, rfl⟩
    refine correct v (fun j => ?_) hv
    obtain ⟨i, -, hi⟩ := mem_image.1 (listed j)
    exact hi ▸ Law.mem_support_pi.1 (Law.mem_support_pi.1 sampled j) i
  · have size (j) : (#(univ.image (L j)) : ℝ) ≤ t + 1 :=
      (Nat.cast_le.2 (card_image_le.trans (by simp))).trans (Nat.ceil_lt_add_one ht.le).le
    calc _ ≤ ∑ _j : Fin k, (1 + (t + 1) * (n + ℓ + 2)) + saving := by gcongr with j; exact size j
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have fills : covered P (fun _ => True) id inputs L ⊆ filled (decodeLists D fun j => univ.image (L j)) := by
      intro x hx
      obtain ⟨v, hv, -, rfl, listed⟩ := mem_covered.1 hx
      exact mem_filled.2 ⟨_, v, fun j => by simpa using listed j, matched v hv, rfl, rfl⟩
    rw [Law.pr_true, mul_one, prod_const, card_univ, Fintype.card_fin] at cover
    rw [div_le_iff₀' (by positivity)]
    refine cover.trans (mul_le_mul ?_ (many.trans (Nat.cast_le.2 (card_le_card fills)))
      (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _) (by positivity))
    gcongr
    exact Nat.le_ceil t

end CostOfPrivacy
