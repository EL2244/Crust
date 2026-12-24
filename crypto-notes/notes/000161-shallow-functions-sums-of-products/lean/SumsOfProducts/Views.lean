import SumsOfProducts.Views.Transfer

/-!
# The views (Section 11)

The views of all the players come from tensor families (`Views.TensorFamilies`). They are small, and they allow pooling
and splitting (`Views.Constructions`). They also allow gathering: `Views.OneAxis` and `Views.Transfer` build a transfer
system, and this file chooses its parameters.
-/

noncomputable section

namespace SumsOfProducts

open Filter

/-- Step 1 of Proposition 11.8. The length `β` of the words can be chosen so that `r ^ (h β)` is within a factor
`W = w ^ a` of a given power of `W`. If `h` is large enough, `r ^ (3 β)` is then much less than `w`. -/
theorem Views.exists_word_length {a r h : ℕ} (Λ n : ℕ) (ha : 0 < a) (hr : 2 ≤ r) (hh : h = 6 * (a * (Λ + 2))) :
    ∀ᶠ w : ℕ in atTop, ∃ v β, Fintype.card (Position n h v) = β ∧
      (w ^ a) ^ (Λ + 1) ≤ r ^ (h * β) ∧ r ^ (h * β) ≤ (w ^ a) ^ (Λ + 2) ∧ n * r ^ (3 * β) ≤ w := by
  have h_pos : 0 < h := by rw [hh]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ (h * h ^ n) := ⟨_, rfl⟩
  have y_large : 1 < y := hy ▸ Nat.one_lt_pow (by positivity) hr
  filter_upwards [eventually_ge_atTop y, eventually_ge_atTop (n ^ 2)] with w y_le n_le
  have w_pos : 0 < w := by omega
  obtain ⟨v, lower, upper⟩ : ∃ v, (w ^ a) ^ (Λ + 1) ≤ y ^ v ∧ y ^ v ≤ (w ^ a) ^ (Λ + 2) :=
    ⟨_, (Nat.lt_pow_succ_log_self y_large _).le,
      Nat.mul_le_mul (Nat.pow_log_le_self y (x := (w ^ a) ^ (Λ + 1)) (by positivity))
        (y_le.trans (Nat.le_self_pow ha.ne' w))⟩
  rw [hy, ← pow_mul r, mul_assoc] at lower upper
  refine ⟨v, h ^ n * v, by simp, lower, upper, ?_⟩
  generalize h ^ n * v = β at upper
  have short : (r ^ (3 * β)) ^ 2 ≤ w := (Nat.pow_le_pow_iff_left (n := a * (Λ + 2)) (by positivity)).1 <| by
    rwa [pow_mul w, ← pow_mul r, ← pow_mul r, show 3 * β * 2 * (a * (Λ + 2)) = h * β by rw [hh]; ring]
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
  rw [mul_pow, sq w]
  exact Nat.mul_le_mul n_le short

open Views in
/-- **Proposition 11.8.** The players of a tensor family have intermediaries and collectors in two further tensor
families, whose spaces on an axis are larger only by the factor `w`, a small power of the side length. It matters that
the exponents `Λ₁` and `c` do not depend on the number `n` of labels that a collector has. -/
theorem exists_transferSystem (a b Λ : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ Λ₁ c Δ : ℕ, ∀ n : ℕ, ∃ Λ₂ : ℕ, ∀ᶠ w : ℕ in atTop,
      ∀ (X S : Type) [Fintype X] [Fintype S] (l Q E z : ℕ) (F : TensorFamily X (w ^ a) l),
        F.Bounded Q ((w ^ a) ^ Λ) E z → Fintype.card S ^ c ≤ (w ^ a) ^ l →
        ∃ F' L : TensorFamily X (w ^ a) l,
          F'.Bounded Q ((w ^ a) ^ Λ₁) (E * w) z ∧ L.Bounded Q ((w ^ a) ^ Λ₂) (E * w) (z + l / b) ∧
          ∃ (Θ : Type) (_ : Fintype Θ) (intermediary : F.Word → Θ → F'.Word) (collector : (Fin n → S) → L.Word),
            Fintype.card F.Word * Fintype.card Θ ≤ ((w ^ a) ^ Λ₁) ^ l ∧
            IsTransferSystem Δ F.view (fun ξ θ => F'.view (intermediary ξ θ)) fun s => L.view (collector s) := by
  obtain ⟨h, hh⟩ : ∃ h, h = 6 * (a * (Λ + 2)) := ⟨_, rfl⟩
  have h_pos : 0 < h := by rw [hh]; positivity
  obtain ⟨Δ, q, q_pos, codes⟩ := exists_listDecodable (Nat.mul_pos h_pos hb)
  refine ⟨Λ + (Λ + 2) * (q * (q + 1) ^ h), (q + 1) ^ h, Δ, fun n => ⟨(Λ + 2) * n, ?_⟩⟩
  filter_upwards [exists_word_length (r := q + 1) Λ n ha (by omega) hh, eventually_gt_atTop 0] with w length w_pos
  obtain ⟨v, β, hβ, lower, upper, small⟩ := length
  have W_pos : 0 < w ^ a := by positivity
  generalize w ^ a = W at lower upper W_pos ⊢
  intro X S _ _ l Q E z F bounded few_labels
  let _ := Classical.decEq F.Symbol
  have carrier (φ i) : Carrier E (F.allowed φ i) := (nonempty_carrier (bounded.allowed φ i)).some
  obtain ⟨C, classes, spaces⟩ := exists_cutting (A := F.Symbol) h_pos hβ
    (bounded.symbols.trans ((Nat.pow_le_pow_right W_pos Λ.le_succ).trans lower))
  obtain ⟨code, decodable⟩ := codes S (Fin l × Position n h v) <| by
    rw [Fintype.card_prod, hβ, Fintype.card_fin]
    refine (Nat.pow_le_pow_iff_left (by positivity)).1 (few_labels.trans ?_)
    calc W ^ l ≤ (((q + 1) ^ h) ^ β) ^ l :=
          Nat.pow_le_pow_left ((Nat.le_self_pow Λ.succ_ne_zero W).trans (lower.trans_eq (pow_mul _ _ _))) l
      _ ≤ ((2 ^ (q + 1) ^ h) ^ β) ^ l := Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le β) l
      _ = (2 ^ (l * β)) ^ (q + 1) ^ h := by simp only [← pow_mul]; exact congrArg _ (by ring)
  have intermediaries : Fintype.card (F.Symbol × C.Class) ≤ W ^ (Λ + (Λ + 2) * (q * (q + 1) ^ h)) := by
    rw [Fintype.card_prod, classes, pow_add W, pow_mul W]
    exact Nat.mul_le_mul bounded.symbols (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by omega) _).trans upper) _)
  have collectors : Fintype.card (Fin n → Position n h v → Fin q) ≤ W ^ ((Λ + 2) * n) := by
    rw [Fintype.card_fun, Fintype.card_fun, hβ, Fintype.card_fin, Fintype.card_fin, pow_mul W]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left q.le_succ β).trans
      ((Nat.pow_le_pow_right q.succ_pos (Nat.le_mul_of_pos_left β h_pos)).trans upper)) n
  have all_pieces (k) : Module.finrank 𝔽₂ (C.allPieces k) ≤ w :=
    (C.finrank_allPieces k).trans ((Nat.mul_le_mul_left n (Nat.pow_le_pow_right q.succ_pos (by omega))).trans small)
  refine ⟨carried carrier C.allPieces z, carried carrier C.space (z + l / b),
    bounded_carried carrier bounded intermediaries all_pieces,
    bounded_carried carrier bounded collectors fun c => (spaces c).trans small,
    Fin l → C.Class, inferInstance, fun a θ i => (a i, θ i), fun s i p j => code (s p) (i, j), ?_,
    isTransferSystem_carried carrier C hb bounded.tolerance decodable⟩
  simpa [mul_pow] using Nat.pow_le_pow_left intermediaries l

end SumsOfProducts
