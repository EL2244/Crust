import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Approximate
import Shared.Cryptography.Noise.FixedWeight
import Shared.Probability.Birthday
import Shared.Probability.Part

/-! # Drawing a uniform permutation, and a uniform vector of a given weight

Give each element a long random key, and sort. -/

noncomputable section
namespace Cryptography
open Complexity Finset Function

section
variable {n : ℕ} {K : Type} [Coded K]

/-- The number of keys that are smaller than key number `i`. -/
def placeOfKey (key : Fin n → K) (i : Fin n) : Fin n :=
  ⟨(univ.filter fun j => ¬enc (key i) ≤ enc (key j)).card,
    (card_lt_card (filter_ssubset.2 ⟨i, mem_univ i, not_not.2 le_rfl⟩)).trans_eq (by simp)⟩

theorem placeOfKey_lt {key : Fin n → K} {i j : Fin n} (lt : enc (key i) < enc (key j)) :
    (placeOfKey key i).val < (placeOfKey key j).val := by
  simp only [placeOfKey]
  refine card_lt_card ⟨fun k hk => ?_, fun sub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, not_le] at hk ⊢
    exact hk.trans lt
  · exact (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ i, not_le.2 lt⟩))).2 le_rfl

theorem placeOfKey_injective {key : Fin n → K} (h : Injective key) : Injective (placeOfKey key) := fun _ _ eq =>
  h (enc_injective (le_antisymm (not_lt.1 fun lt => (placeOfKey_lt lt).ne (congrArg _ eq.symm))
    (not_lt.1 fun lt => (placeOfKey_lt lt).ne (congrArg _ eq))))

/-- The permutation that sorts the keys, if they are distinct. -/
def permOfKeys (key : Fin n → K) : Equiv.Perm (Fin n) :=
  if h : ∀ i j, placeOfKey key i = placeOfKey key j → i = j then
    .ofBijective (placeOfKey key) (Finite.injective_iff_bijective.1 fun i j => h i j) else 1

theorem permOfKeys_apply (key : Fin n → K) (k : Fin n) :
    permOfKeys key k = if ∀ i j, placeOfKey key i = placeOfKey key j → i = j then placeOfKey key k else k := by
  unfold permOfKeys
  split_ifs <;> rfl

theorem permOfKeys_comp {key : Fin n → K} (h : Injective key) (τ : Equiv.Perm (Fin n)) :
    permOfKeys (fun i => key (τ i)) = permOfKeys key * τ := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Equiv.Perm.mul_apply, permOfKeys_apply, permOfKeys_apply,
    ite_eq_left fun _ _ eq => placeOfKey_injective (key := fun i => key (τ i)) (h.comp τ.injective) eq,
    ite_eq_left fun _ _ eq => placeOfKey_injective h eq]
  simp only [placeOfKey, card_filter]
  exact Equiv.sum_comp τ fun j => if ¬enc (key (τ i)) ≤ enc (key j) then 1 else 0

theorem close_permOfKeys [Fintype K] [Nonempty K] :
    Close (n ^ 2 / Fintype.card K) (law (permOfKeys : (Fin n → K) → _)) (unif (Equiv.Perm (Fin n))) := by
  have shuffle : law (permOfKeys : (Fin n → K) → _) =
      (unif (Fin n → K)).bind fun key => law fun τ : Equiv.Perm (Fin n) => permOfKeys fun i => key (τ i) :=
    ((law_prod_const fun τ : Equiv.Perm (Fin n) => law_comp (law_restrict τ.injective) permOfKeys).symm).trans
      (law_prod' fun p : Equiv.Perm (Fin n) × (Fin n → K) => permOfKeys fun i => p.2 (p.1 i))
  rw [shuffle, ← Law.bind_const (unif (Fin n → K)) (unif (Equiv.Perm (Fin n)))]
  refine (Close.of_bad _ (bad := fun key => ¬Injective key) fun key h => ?_).mono (pr_not_injective.trans (by simp))
  simp only [permOfKeys_comp (not_not.1 h), law_mul_left]

end

universe u
variable {α : Type u} {e : α → Tree} {n w : α → ℕ}

theorem ptime_permOfKeys {K : α → Type} [∀ a, Coded (K a)] {key : ∀ a, Fin (n a) → K a} (hn : PTime e n)
    (h : PTime e key) : PTime e fun a => permOfKeys (key a) := by
  have place : PTime (ext e fun a => Fin (n a)) fun p => placeOfKey (key p.1) p.2 := by
    unfold placeOfKey
    ptime [PDec.enc_le]
  refine PTime.equiv ?_
  simp only [permOfKeys_apply]
  ptime

@[ptime] theorem PUniform.perm (hn : PTime e n) : PUniform e fun a => Fin (n a) ≃ Fin (n a) := by
  refine ⟨inferInstance, inferInstance, fun p => law (permOfKeys : (Fin (n p.1) → Str (n p.1 * n p.1 + p.2)) → _),
    PSample.law (by ptime) (ptime_permOfKeys (by ptime) .var), fun p => close_permOfKeys.mono ?_⟩
  have le : (n p.1 : ℝ) ^ 2 ≤ 2 ^ (n p.1 * n p.1) := by rw [sq]; exact_mod_cast Nat.lt_two_pow_self.le
  have card : (Fintype.card (Str (n p.1 * n p.1 + p.2)) : ℝ) = 2 ^ (n p.1 * n p.1) * 2 ^ p.2 := by simp [pow_add]
  rw [card, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 le) (by positivity)

@[ptime] theorem PUniform.fin (hn : PTime e n) : PUniform e fun a => Fin (n a + 1) := by
  refine ⟨inferInstance, inferInstance, (PApprox.law (f := fun a (π : Equiv.Perm (Fin (n a + 1))) => π ⟨0, Nat.succ_pos _⟩)
    (.perm hn.succ) (by ptime)).congr fun a => (law_eq_unif_of_symm fun i j => ⟨Equiv.mulLeft (Equiv.swap i j), ?_⟩).symm⟩
  intro π
  show Equiv.swap i j (π _) = i ↔ _
  rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]

@[ptime] protected theorem PApprox.fixedWeight (hn : PTime e n) (hw : PTime e w) :
    PApprox e fun a => fixedWeight (n a) (w a) := by
  refine PApprox.congr (ν := fun a => if w a ≤ n a then
    law fun (π : Equiv.Perm (Fin (n a))) i => if (π i).val < w a then (1 : F2) else 0 else unif (Str (n a))) (by ptime)
    fun a => ?_
  split_ifs with le
  · refine Eq.trans (congrArg _ ?_) (law_perm_eq_fixedWeight fun i : Fin (n a) => if i.val < w a then (1 : F2) else 0).symm
    have ones : (univ.filter fun i : Fin (n a) => (if i.val < w a then (1 : F2) else 0) ≠ 0) =
        univ.image (Fin.castLE le) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      exact ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, eq⟩ => eq ▸ j.2⟩
    rw [hammingNorm, ones, card_image_of_injective _ (Fin.castLE_injective le), card_univ, Fintype.card_fin]
  · rw [Cryptography.fixedWeight, Law.cond, dite_eq_right]
    intro pos
    obtain ⟨z, hz⟩ := ((unif (Str (n a))).cond (hammingNorm · = w a)).support_nonempty
    exact le (((Law.mem_support_cond pos).1 hz).2.ge.trans (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin _)))

end Cryptography
