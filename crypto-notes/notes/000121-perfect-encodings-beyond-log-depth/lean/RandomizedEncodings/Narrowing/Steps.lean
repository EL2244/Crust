import RandomizedEncodings.Calls.Chains

/-! # From links to steps (Lemma 7.6)

A link accepts only whole batches. To encode an arbitrary list of labels, sort it by predicate and pad each key to a
whole number of batches. Along a chain the rates multiply, but the paddings only add. -/

noncomputable section

namespace RandomizedEncodings

open Complexity Finset

variable {Y ι : Type} [Finite ι] {ϰ ρ w τ : ℕ} {S Z : Set (Y → F2)}

/-- A key of any length, padded with at most one batch. -/
theorem Link.encodedBy {ψ : Y → F2} (h : Link ϰ ρ ψ Z) :
    EncodedBy (key ι ψ) (labelsOf Z) (ρ * (Nat.card ι + 2 ^ ϰ)) ϰ ϰ := by
  obtain ⟨B, hB, hBϰ, batch⟩ := h
  have batches := (batch.copies (Fin (Nat.card ι / B + 1))).rename (A := key (Fin (Nat.card ι / B + 1) × Fin B) ψ)
    (Equiv.refl _) fun _ ha b i => ha (b, i)
  have := Nat.div_add_mod' (Nat.card ι) B
  have := Nat.mod_lt (Nat.card ι) hB
  refine (batches.shorten ?_).mono ?_ le_rfl le_rfl
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.succ_mul]
    omega
  · rw [Nat.card_fin, mul_left_comm, Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (by omega)

/-- **Lemma 7.6 (a).** -/
theorem encodedBy_of_links {M : Finset (Y → F2)} (h : ∀ φ ∈ M, Link ϰ ρ φ Z) {ψ : ι → Y → F2} (hψ : ∀ i, ψ i ∈ M) :
    EncodedBy (calls fun i => label (ψ i)) (labelsOf Z) (ρ * (Nat.card ι + #M * 2 ^ ϰ)) ϰ ϰ := by
  let predicate (i : ι) : M := ⟨ψ i, hψ i⟩
  have keys := EncodedBy.concat fun φ : M => (h φ φ.2).encodedBy (ι := {i // predicate i = φ})
  refine (keys.rename (Equiv.sigmaFiberEquiv predicate) ?_).mono ?_ le_rfl le_rfl
  · rintro a ha _ ⟨i, rfl⟩
    exact ha i
  · rw [← mul_sum, sum_add_distrib, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv predicate)]
    simp

/-- **Lemma 7.6 (b).** A chain of links encodes any list of labels. -/
theorem Chain.encodedBy (h : Chain ϰ ρ w τ S Z) {ψ : ι → Y → F2} (hψ : ∀ i, ψ i ∈ S) :
    EncodedBy (calls fun i => label (ψ i)) (labelsOf Z) (2 ^ (τ * ρ) * (Nat.card ι + τ * 2 ^ (w + ϰ)))
      (τ * ϰ) (τ * ϰ) := by
  classical
  induction τ generalizing S ι with
  | zero => simpa using EncodedBy.refl (T := 0) (D := 0) (𝒞 := labelsOf Z) fun i => ⟨ψ i, h (hψ i), rfl⟩
  | succ τ ih =>
    obtain ⟨⟨M, hM, hw⟩, next, link, rest⟩ := h
    obtain ⟨κ, _, C, hκ, hC, first⟩ := encodedBy_of_links (M := M.filter (· ∈ S))
      (fun φ hφ => link φ (mem_filter.1 hφ).2) fun i => mem_filter.2 ⟨hM (hψ i), hψ i⟩
    choose φ hφ e using hC
    obtain rfl : (fun j => label (φ j)) = C := funext e
    refine (first.encodedBy (ih rest hφ)).mono ?_ (by linarith) (by linarith)
    have padded : Nat.card κ ≤ 2 ^ ρ * (Nat.card ι + 2 ^ (w + ϰ)) := hκ.trans <| by
      rw [pow_add]
      gcongr
      exact (card_filter_le _ _).trans hw
    calc _ ≤ 2 ^ (τ * ρ) * (2 ^ ρ * (Nat.card ι + 2 ^ (w + ϰ)) + 2 ^ ρ * (τ * 2 ^ (w + ϰ))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add padded (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos ρ)))
      _ = _ := by ring

end RandomizedEncodings
