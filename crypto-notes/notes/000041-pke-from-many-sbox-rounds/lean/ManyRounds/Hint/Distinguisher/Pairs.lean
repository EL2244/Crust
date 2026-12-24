import ManyRounds.Cipher.LookUniform
import ManyRounds.Cipher.Normalization
import ManyRounds.Hint.Slots
import ManyRounds.Hint.Views

/-! # Dealing out the known pairs

The N^(5Dr) known pairs are enough for the pools of all stages and for λ pools more, which we keep for verification. -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Lists

set_option synthInstance.maxSize 1024

variable {D u R Z : ℕ} {C : Design D u} (L : Lists C R)

/-- An entry of type Y for each member of each pool of the stages. -/
abbrev Dealt (Y : Type) : Type := ∀ j : Fin R, L.Slot j → Fin (poolSize R D u) → Y

/-- The same for the pools that are kept for verification. -/
abbrev Unused (R D u : ℕ) (Y : Type) : Type := Fin (seedLength R D u) → Fin (poolSize R D u) → Y

/-- The names of all the pairs that we use. -/
abbrev PairName : Type :=
  (Σ j : Fin R, L.Slot j × Fin (poolSize R D u)) ⊕ Fin (seedLength R D u) × Fin (poolSize R D u)

def deal (Y : Type) : (PairName L → Y) ≃ Dealt L Y × Unused R D u Y where
  toFun f := (fun j σ k => f (.inl ⟨j, σ, k⟩), fun v k => f (.inr (v, k)))
  invFun p := Sum.elim (fun i => p.1 i.1 i.2.1 i.2.2) fun i => p.2 i.1 i.2
  left_inv f := funext fun i => by cases i <;> rfl
  right_inv _ := rfl

/-- What the reduction starts from: its hash tables, and the pools with their ciphertexts. The second argument is the
constant by which the cipher differs from one whose S-boxes fix 0. -/
def given (ω : L.Outcome × State D C.K) : Hashes L × Dealt L (State D C.K × State D C.K) :=
  (ω.1.hash, fun j σ k => (ω.1.pools j σ k, ω.1.key.encrypt (ω.1.pools j σ k) + ω.2))

theorem twenty_seeds_le (large : Large R D u) : 20 * seedLength R D u ≤ 4 ^ u := by
  have := gap_ge (R := R) (D := D)
  have := large.gap_le
  have square := repeats_pow_le (R := R) (D := D) (u := u) 0 (k := 2) (by omega)
  have le := seedLength_le_repeats (R := R) (D := D) (u := u) 0
  rw [Nat.pow_two] at square
  exact ((Nat.mul_le_mul (by omega) le).trans square).trans (Nat.pow_le_pow_left (by decide) u)

theorem card_pairName (large : Large R D u) : Fintype.card (PairName L) ≤ (4 ^ u) ^ (5 * D * (R + 1)) := by
  have seeds := twenty_seeds_le large
  have wide := large.wide
  have rounds : R + 1 ≤ 4 ^ u := by
    have := Nat.le_mul_of_pos_right (R + 1) (Nat.pow_pos (n := 2) (show 0 < D by omega))
    have := large.gap_le
    rw [gap] at this
    omega
  have slots (j : Fin R) : Fintype.card (L.Slot j × Fin (poolSize R D u)) ≤ 4 ^ u * poolSize R D u := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (repeats_pos R D u j))).trans (L.card_slot large j.2))
  calc Fintype.card (PairName L) ≤ ∑ _j : Fin R, 4 ^ u * poolSize R D u + 4 ^ u * poolSize R D u := by
        rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact Nat.add_le_add (sum_le_sum fun j _ => slots j) (Nat.mul_le_mul_right _ (by omega))
    _ = (R + 1) * (4 ^ u * poolSize R D u) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.succ_mul R]
    _ ≤ 4 ^ u * (4 ^ u * poolSize R D u) := Nat.mul_le_mul_right _ rounds
    _ ≤ _ := by
      rw [poolSize, ← Nat.pow_succ', ← Nat.pow_succ']
      refine Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ?_
      have := Nat.le_mul_of_pos_right D (Nat.succ_pos R)
      simp only [Nat.succ_eq_add_one, Nat.mul_assoc] at this ⊢
      omega

theorem below_birthday_bound (large : Large R D u) : 200 * Fintype.card (PairName L) ^ 2 ≤ Fintype.card (State D C.K) := by
  have four : 4 ≤ 4 ^ u := Nat.le_self_pow (Nat.ne_of_gt large.u_pos) 4
  refine (Nat.mul_le_mul (le_trans (by decide) (Nat.pow_le_pow_left four 4))
    (Nat.pow_le_pow_left (card_pairName L large) 2)).trans ?_
  rw [C.card_state, ← Nat.pow_mul (4 ^ u), ← Nat.pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have wide := large.wide
  have square := Nat.mul_le_mul_left D wide
  have : D ≤ D * (R + 1) := Nat.le_mul_of_pos_right D (Nat.succ_pos R)
  rw [Nat.mul_left_comm] at square
  rw [Nat.pow_two, Nat.mul_assoc 5]
  omega

/-- If the cipher is secure, the unused pools look uniform even to someone who holds everything else. -/
theorem unused_pools_look_uniform (large : Large R D u)
    (secure : PairsLookUniform (C.cipher (R + 1)) ((4 ^ u) ^ (5 * D * (R + 1))) Z) :
    (law fun ω : (L.Outcome × State D C.K) × Unused R D u (State D C.K) =>
      (given L ω.1, fun v k => (ω.2 v k, ω.1.1.key.encrypt (ω.2 v k) + ω.1.2))) ≈[Z, 7 / 20]
    law fun ω : (Hashes L × Dealt L (State D C.K × State D C.K)) × Unused R D u (State D C.K × State D C.K) =>
      (ω.1, ω.2) := by
  let pairs (E : State D C.K → State D C.K) (p : PairName L → State D C.K) (i : PairName L) := (p i, E (p i))
  have normalized : (law fun ω : (C.Key R × State D C.K) × _ => pairs (fun p => ω.1.1.encrypt p + ω.1.2) ω.2)
      ≈[Z, 7 / 20] unif _ := by
    have same := congrArg (Law.bind · fun E => law (pairs E)) (C.law_cipher R)
    simp only [law_bind] at same
    have := secure.pseudorandom (PairName L) (card_pairName L large) (below_birthday_bound L large)
    rw [law_prod] at this ⊢
    exact same ▸ this
  let arrange (H : Hashes L) (x : PairName L → State D C.K × State D C.K) :=
    ((H, fun j σ k => x (.inl ⟨j, σ, k⟩)), fun v k => x (.inr (v, k)))
  have arranged := Indist.law_prod (Y := fun ω : Hashes L × _ => arrange ω.1 ω.2)
    (X := fun ω : Hashes L × (C.Key R × State D C.K) × _ =>
      arrange ω.1 (pairs (fun p => ω.2.1.1.encrypt p + ω.2.1.2) ω.2.2))
    fun H => normalized.map_proj (f := arrange H) (by simp only [arrange]; fun_prop)
  let real : (L.Outcome × State D C.K) × Unused R D u (State D C.K) ≃
      Hashes L × (C.Key R × State D C.K) × (PairName L → State D C.K) :=
    ⟨fun ω => (ω.1.1.hash, (ω.1.1.key, ω.1.2), (deal L _).symm (ω.1.1.pools, ω.2)),
      fun ω => ((⟨ω.2.1.1, (deal L _ ω.2.2).1, ω.1⟩, ω.2.1.2), (deal L _ ω.2.2).2),
      fun _ => rfl, fun ω => Prod.ext rfl (Prod.ext rfl ((deal L _).symm_apply_apply ω.2.2))⟩
  let ideal : (Hashes L × Dealt L (State D C.K × State D C.K)) × Unused R D u (State D C.K × State D C.K) ≃
      Hashes L × (PairName L → State D C.K × State D C.K) :=
    (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (deal L _).symm)
  rw [← law_equiv real, ← law_equiv ideal] at arranged
  exact arranged

end ManyRounds.Receiver
