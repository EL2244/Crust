import ConstantDepthEncryption.NoErrors.Construction

/-!
# Eve does not notice the caps (the second half of Lemma 8.3)

Each mask is nearly uniform, and the executions of each dealer are nearly independent. The errors add up over the guess tree.
-/

noncomputable section

namespace ConstantDepthEncryption

open Real

/-- A table of independent samples may be drawn by rows or by columns. -/
theorem iid_comm {X : Type} (μ : Law X) (ι κ : Type) [Finite ι] [Finite κ] :
    (μ.iid ι).iid κ = ((μ.iid κ).iid ι).map fun x k i => x i k := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine Law.eq_map_of_mass_equiv (Equiv.piComm fun (_ : ι) (_ : κ) => X) fun x => ?_
  simp only [Law.mass_pi]
  exact Finset.prod_comm

variable {F : Type} [Field F] [Fintype F] {L : List (Level F)} {m : ℕ} {β : ℝ}

theorem card_support_unif (X : Type) [Finite X] [Nonempty X] : (unif X).support.card ≤ Nat.card X := by
  have := Fintype.ofFinite X
  exact (Finset.card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm

theorem drawKeyTree_close (fits : Fits L m β) : Close (guesses L * (m / 2 ^ m)) (drawKeyTree m L) (unif (KeyTree L)) := by
  induction L with
  | nil => exact .of_eq (Subsingleton.elim (α := Law Unit) _ _) (by positivity)
  | cons l L ih =>
    have nodes : 1 + Nat.card l.points * guesses L ≤ (guesses (l :: L) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.card_pos (α := l.Mask))
    rw [← unif_prod_unif, unif_fun]
    refine ((rounded_close ((card_support_unif _).trans fits.masks)).prod ((ih fits.tail).iid l.points)).mono
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right nodes (by positivity)))
    rw [Nat.card_eq_fintype_card]
    ring

theorem prepareAll_close (fits : Fits L m β) :
    Close (guesses L * (m ^ 5 * exp (-β))) (prepareAll m L) ((prepare L).iid (Fin m)) := by
  induction L with
  | nil => exact .of_eq (Subsingleton.elim (α := Law (Fin m → Unit)) _ _) (by positivity)
  | cons l L ih =>
    have := Fintype.ofFinite l.Mask
    -- Independent executions can also be drawn one guess at a time.
    have byGuesses : (prepare (l :: L)).iid (Fin m) =
        ((((Law.pi l.sharing).iid (Fin m)).prod (((prepare L).iid (Fin m)).iid l.points)).iid l.Mask).map
          fun X ρ h => ((X h).1 ρ, fun x => (X h).2 x ρ) := by
      have one : ((Law.pi l.sharing).prod ((prepare L).iid l.points)).iid (Fin m) =
          (((Law.pi l.sharing).iid (Fin m)).prod (((prepare L).iid (Fin m)).iid l.points)).map
            fun X ρ => (X.1 ρ, fun x => X.2 x ρ) :=
        (Law.pi_prod _ _).trans (by rw [← Law.iid, ← Law.iid, iid_comm]; rfl)
      rw [prepare, iid_comm, one, Law.iid, Law.pi_map]
      rfl
    rw [byGuesses]
    refine ((((dealer_close fits.root).prod ((ih fits.tail).iid l.points)).iid l.Mask).map _).mono (le_of_eq ?_)
    simp only [guesses, Nat.card_eq_fintype_card]
    push_cast
    ring

/-- **What Eve sees is close to a key of the basic scheme with `m` independent encryptions.** -/
theorem error_free_close (fits : Fits L m β) (b : Bool) :
    Close (m ^ 2 / 2 ^ m + m ^ 6 * exp (-β)) ((errorFreeScheme L m).view fun _ => b) ((basicScheme L m).view fun _ => b) := by
  have few : (guesses L : ℝ) ≤ m := by exact_mod_cast fits.guesses_lt.le
  have keys : Close (m ^ 2 / 2 ^ m) (errorFreeScheme L m).gen (basicScheme L m).gen :=
    ((drawKeyTree_close fits).map _).mono ((mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by ring))
  have ciphertexts pk : Close (m ^ 6 * exp (-β)) ((errorFreeScheme L m).enc pk b) ((basicScheme L m).enc pk b) := by
    simp only [basicScheme, encrypt, Law.iid, Law.pi_map]
    exact ((prepareAll_close fits).map _).mono ((mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by ring))
  exact keys.bind_bind fun k => (ciphertexts k.1).map _

end ConstantDepthEncryption
