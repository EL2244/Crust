import SmallMemory.Ideal.Protocol
import Shared.LinearAlgebra.Estimates

/-!
# Alice's messages reveal no shortcut (Lemma 6.2)

Fix Bob's secrets. Alice's messages determine her choices at the leaves, and there are hardly more messages than choices. So, up to
a factor of 3, her messages are uniform whatever the secrets are.
-/

noncomputable section
namespace SmallMemory
open Finset
variable {n h : ℕ}

/-- What Alice says: three offsets for each vertex above the leaves, and one name for each tree. -/
abbrev Messages (n h : ℕ) :=
  (∀ t : Fin h, Fin (width n h (t + 1)) → Fin 3 → ZMod (size n h (t + 1))) × (Fin n → ZMod (size n h (h + 1)))

/-- The four offsets of a vertex, of which the first is zero. -/
def Messages.offsets (m : Messages n h) : (t v : ℕ) → Fin 4 → ZMod (size n h t)
  | 0, _ => 0
  | t + 1, v => if inside : t < h ∧ v < width n h (t + 1) then Fin.cons 0 (m.1 ⟨t, inside.1⟩ ⟨v, inside.2⟩) else 0

/-- Alice's messages depend only on the injections and on her choices, and not on the hash. -/
def aliceMessages (S : Secrets n h) (choices : Choices n h) : Messages n h :=
  (fun t v ℓ => aliceName S choices t (4 * v + ℓ.succ) - aliceName S choices t (4 * v), fun v => aliceName S choices h v)

theorem offsets_aliceMessages (H : Hash n) (S : Secrets n h) (choices : Choices n h) {t v : ℕ} (ht : t ≤ h)
    (hv : v < width n h t) : (aliceMessages S choices).offsets t v = offsets H S choices t v := by
  rcases t with _ | t
  · rfl
  funext ℓ
  rw [offsets_succ H S choices (by omega), Messages.offsets, dite_eq_left ⟨ht, hv⟩]
  cases ℓ using Fin.cases <;> simp [aliceMessages]

theorem IdealSecrets.name_injective (ω : IdealSecrets n h) {t v : ℕ} (ht : t ≤ h) (hv : v < width n h t) :
    Function.Injective (ω.secrets.name t v) := by
  simp only [IdealSecrets.secrets, dite_eq_left (And.intro (Nat.lt_succ_of_le ht) hv)]
  exact Function.Embedding.injective _

/-- Alice's name at a vertex gives her row there, and that row and the offsets give her names at the children. -/
theorem aliceMessages_injective (ω : IdealSecrets n h) : Function.Injective (aliceMessages ω.secrets) := by
  intro c c' same
  have names (depth t : ℕ) (ht : t + depth = h) (v : ℕ) (hv : v < width n h t) :
      aliceName ω.secrets c t v = aliceName ω.secrets c' t v := by
    induction depth generalizing t v with
    | zero =>
      obtain rfl : t = h := ht
      exact congrArg (·.2 ⟨v, by simpa using hv⟩) same
    | succ depth ih =>
      have lt : t < h := by omega
      obtain ⟨u, ℓ, rfl⟩ : ∃ (u : ℕ) (ℓ : Fin 4), v = 4 * u + ℓ := ⟨v / 4, ⟨v % 4, by omega⟩, (Nat.div_add_mod v 4).symm⟩
      have hu : u < width n h (t + 1) := by rw [width_eq lt] at hv; omega
      have first : aliceName ω.secrets c t (4 * u) = aliceName ω.secrets c' t (4 * u) :=
        ω.name_injective lt hu (ih (t + 1) (by omega) u hu)
      cases ℓ using Fin.cases with
      | zero => exact first
      | succ ℓ => simpa only [aliceMessages, first, sub_left_inj] using congrArg (·.1 ⟨t, lt⟩ ⟨u, hu⟩ ℓ) same
  funext v
  simpa only [aliceRow, dite_eq_left v.2] using ω.name_injective (Nat.zero_le h) v.2 (names h 0 (zero_add h) v v.2)

/-- The messages consist of as many numbers as there are leaves. -/
theorem sum_width_add {t : ℕ} (ht : t ≤ h) : ∑ s : Fin t, 3 * width n h (s + 1) + width n h t = width n h 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih (by omega), Fin.sum_univ_castSucc, width_eq (t := t) ht]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

theorem card_messages_le : Fintype.card (Messages n h) ≤ size n h (h + 1) ^ width n h 0 := by
  rw [← sum_width_add le_rfl, width_top, pow_add, ← prod_pow_eq_pow_sum]
  simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ZMod.card, ← pow_mul]
  gcongr with t
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- The spare names cost a factor of `(1 + 1 / V) ^ V`. -/
theorem size_pow_width_le : (size n h (h + 1) : ℝ) ^ width n h 0 ≤ 3 * (2 ^ n) ^ width n h 0 := by
  let x : ℝ := (h + 1) * spare n h / 2 ^ n
  have nonneg : 0 ≤ x := by positivity
  have small : width n h 0 * x ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact_mod_cast mul_spare_le (n := n) (le_refl (h + 1))
  have : (size n h (h + 1) : ℝ) = (1 + x) * 2 ^ n := by simp only [size, x]; push_cast; field_simp
  rw [this, mul_pow]
  gcongr
  exact (Real.one_add_pow_le_exp_mul (by linarith) _).trans ((Real.exp_le_exp.2 small).trans Real.exp_one_lt_three.le)

/-- **Lemma 6.2.** Replacing Alice's messages by uniform ones costs a factor of at most 3. -/
theorem ex_aliceMessages_le (ω : IdealSecrets n h) {F : Messages n h → ℝ} (nonneg : ∀ m, 0 ≤ F m) :
    ((unif (Choices n h)).ex fun choices => F (aliceMessages ω.secrets choices)) ≤ 3 * (unif (Messages n h)).ex F := by
  have few : (Fintype.card (Messages n h) : ℝ) ≤ 3 * Fintype.card (Choices n h) := by
    refine (Nat.cast_le.2 card_messages_le).trans ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, size_zero]
    exact_mod_cast size_pow_width_le
  rw [ex_unif, div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  calc ∑ choices, F (aliceMessages ω.secrets choices)
      = ∑ m ∈ univ.map ⟨_, aliceMessages_injective ω⟩, F m := (sum_map univ ⟨_, aliceMessages_injective ω⟩ F).symm
    _ ≤ ∑ m, F m := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun m _ _ => nonneg m
    _ = Fintype.card (Messages n h) * (unif _).ex F := sum_eq_card_mul_ex_unif F
    _ ≤ 3 * Fintype.card (Choices n h) * (unif _).ex F := mul_le_mul_of_nonneg_right few (Law.ex_nonneg _ F nonneg)
    _ = _ := mul_right_comm _ _ _

end SmallMemory
