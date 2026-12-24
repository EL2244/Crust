import NearLinearGoldreich.Identity.Digest.AllSteps
import Foundations.Math.Growth

/-! # One digest for many lists (Lemma 13.2)

The lists and the digest are cut into words. A word of the digest is the sum of the words that it meets, each multiplied
bitwise by the codeword of a block. When two words meet they share the variables of a monomial about equally
(`Digest/Exchange`). The pairs that meet form a band (`Digest/Band`), which nearly all variables leave as bits of the
digest (`Digest/AllSteps`). This file chooses the numbers. -/
noncomputable section
namespace NearLinearGoldreich
open Filter Function Pke Pke.NormalForm

/-- Any number of lists of m bits, each with a team of Q⁴ blocks of f bits, have one digest of m' bits. It can stand in
for any one list, up to coefficients of low degree in that list and terms of low degree in one block of its team. -/
def HasDigest (Q f m m' : ℕ) : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J], ∃ ζ : (J → V m) → (J × Fin (Q ^ 4) → V f) → V m',
  ∀ (Ω : Type) (p : Ω → J → V m) (y : Ω → J × Fin (Q ^ 4) → V f) (a : J),
    Via (fun ω => (p ω a, y ω)) ≤ NormalForm.Poly (Q ^ 6 * f) (bitsOf (p · a)) * Via (fun ω => (ζ (p ω) (y ω), y ω)) ⊔
      ⨆ i, NormalForm.Poly (Q ^ 4) (bitsOf (y · (a, i))) * Via fun ω => (p ω, update (y ω) (a, i) 0)

/-- **Lemma 13.2.** The digest is hardly longer than one list. -/
theorem hasDigest : ∀ᶠ Q : ℕ in atTop, ∀ f m m', 0 < f → m ≤ 2 ^ Q → m + m / Q + Q ^ 4 ≤ m' → HasDigest Q f m m' := by
  have steps : ∀ᶠ Q : ℕ in atTop, Q * (24 * Q * Q) + (Q + 1) * (24 * Q * Q) ≤ Q ^ 4 := by growth
  have exceptions : ∀ᶠ Q : ℕ in atTop, 2 * Q ^ 4 * ((Q + 1 + 2) * ((72 * Q) ^ 2 + 1)) ≤ 2 ^ Q := by growth
  have degree : ∀ᶠ Q : ℕ in atTop, 4 * Q ^ 4 + 12 * (72 * Q) * Q ^ 4 ≤ Q ^ 6 := by growth
  filter_upwards [eventually_ge_atTop 1, steps, exceptions, degree] with Q pos steps exceptions degree f m m' hf hm hm' J _ _
  obtain ⟨D, hM⟩ := Digest.exists_band pos
  have N_pos : 0 < 24 * Q * Q := by positivity
  generalize 24 * Q * Q = N at *
  -- A list has Q N words of w bits, and the digest has (Q + 1) N.
  obtain ⟨w, hw⟩ : ∃ w, w = m / (Q * N) + 1 := ⟨_, rfl⟩
  have fits : m ≤ Q * N * w := hw ▸ (Nat.lt_mul_div_succ m (Nat.mul_pos pos N_pos)).le
  have narrow : w ≤ 2 ^ Q * 2 := by have := Nat.div_le_self m (Q * N); have := Nat.two_pow_pos Q; omega
  have short : (Q + 1) * N * w ≤ m' := by
    have whole := Nat.mul_div_le m (Q * N)
    have extra := Nat.mul_div_le (m / Q) N
    rw [Nat.div_div_eq_div_mul] at extra
    rw [hw, mul_add_one, add_one_mul, add_mul]
    rw [add_one_mul] at steps
    omega
  obtain ⟨c, code⟩ := Digest.exists_code (Pos := Fin w) (t := 72 * Q) (q := Q + 1) (by omega) hf (by simpa [pow_succ] using narrow)
  obtain ⟨write⟩ : Nonempty ((Fin ((Q + 1) * N) × Fin w → F2) ↪ V m') :=
    Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos short)
  let words (p : J → V m) (a : J) (v : Fin (Q * N) × Fin w) : F2 := resize m (Q * N * w) (p a) (finProdFinEquiv v)
  refine ⟨fun p y => write (D.digest steps c (words p) y), fun Ω p y a => le_trans (Via.le_via fun ω ω' e => ?_)
    ((D.all_steps steps c (fun ω => words (p ω)) y a (ρ := Q ^ 6 * f) (κ := Q ^ 4) code ?_ ?_).trans
      (sup_le_sup (mul_le_mul' (Poly.mono le_rfl (bitsOf_le fun v => ?_)) (Via.le_via fun ω ω' e => ?_))
        (iSup_mono fun i => mul_le_mul' le_rfl (Via.le_via fun ω ω' e => congrArg (Prod.map words id) e))))⟩
  · exact Prod.ext (resize_injective fits (funext (finProdFinEquiv.surjective.forall.2 (congrFun (congrArg Prod.fst e)))))
      (congrArg Prod.snd e :)
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 steps)).trans
      (exceptions.trans (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by decide) Q)))
  · have bound : Q * N * w * 2 + 6 * (72 * Q * f) * ((Q * N + (Q + 1) * N) * (2 * 2 ^ Q)) ≤ Q ^ 6 * f * 2 ^ Q :=
      calc _ ≤ Q ^ 4 * f * (2 ^ Q * 2) * 2 + 6 * (72 * Q * f) * (Q ^ 4 * (2 * 2 ^ Q)) :=
            Nat.add_le_add (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (le_trans (by omega) (Nat.le_mul_of_pos_right _ hf)) narrow))
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ steps))
        _ = (4 * Q ^ 4 + 12 * (72 * Q) * Q ^ 4) * f * 2 ^ Q := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right f degree)
    rw [hM, Fintype.card_fin]
    exact_mod_cast bound
  · simp only [words, resize_apply]
    split_ifs
    exacts [bit_mem_bitsOf (p · a) _, zero_mem _]
  · exact Prod.ext (write.injective (congrArg Prod.fst e)) (congrArg Prod.snd e :)

end NearLinearGoldreich
