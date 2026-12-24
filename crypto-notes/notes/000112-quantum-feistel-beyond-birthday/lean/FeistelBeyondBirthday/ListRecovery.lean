import FeistelBeyondBirthday.ListRecovery.Blocks
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-! # The rounds are an expander (Lemma 11.1)

Under almost every key, a set of plaintexts cannot stay inside short lists of entries for many rounds, unless it is hardly larger than
the lists. The set and the lists are chosen after the key.

The key enters through two facts: few plaintexts share two entries (`Multicollision`), and what a plaintext reads before two adjacent
rounds is nearly independent of what it reads after them (`Decoupling`). The rest is deterministic. The set is thinned (`Blocks`) and then
put inside sparser and sparser containers (`Tree`). -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Filter Finset Function

/-- The rounds are an expander. If a set of plaintexts reads at most `m` entries in each round of `P`, then each of these rounds
has thinned it by a power of `m / B`, until about `m` plaintexts are left. All this holds up to a factor `Δ`. -/
def ListRecoverable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ} (key : Fin r → G → G) (Δ : ℝ) : Prop :=
  ∀ (m : ℕ) (P : Finset ℕ) (T : Finset (G × G)), P ⊆ range r → (∀ h ∈ P, #(T.image (entry key h)) ≤ m) →
    #T ≤ Δ * max (m : ℝ) ((Fintype.card G : ℝ) ^ 2 * (m / Fintype.card G : ℝ) ^ (#P / 24 : ℝ))

theorem ListRecoverable.mono {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ} {key : Fin r → G → G} {Δ Δ' : ℝ}
    (h : ListRecoverable key Δ) (hΔ : Δ ≤ Δ') : ListRecoverable key Δ' := fun m P T hP lists =>
  (h m P T hP lists).trans (mul_le_mul_of_nonneg_right hΔ (le_max_of_le_left m.cast_nonneg))

namespace ListRecovery
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r Ξ : ℕ}

/-- Almost every key is typical. -/
theorem pr_not_typical_le {k : ℕ} (two : 2 ≤ k) (hk : 16 * (1 + r * Fintype.card G) ≤ 2 ^ k) :
    ((unif (Fin r → G → G)).pr fun key => ¬Typical (path key) r (4 * k)) ≤ ((r * Fintype.card G) ^ 2 + r) * (1 / 2) ^ k := by
  refine (Law.pr_le_add _ fun key h => not_and_or.1 fun both => h ⟨pr_path_mem key, both.1, both.2⟩).trans ?_
  rw [add_mul]
  exact add_le_add ((pr_not_fewShareTwo_le (by omega)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (sq_nonneg _))) (pr_not_decoupledEverywhere_le hk)

/-- A set of rounds meets about a quarter as many complete blocks of four. -/
theorem exists_blocks_meeting {P : Finset ℕ} (hP : P ⊆ range r) :
    ∃ S ⊆ range (r / 4), #P ≤ 4 * (#S + 1) ∧ ∀ i ∈ S, ∃ h ∈ P, h / 4 = i := by
  refine ⟨(P.image (· / 4)).erase (r / 4), fun i hi => ?_, ?_, fun i hi => mem_image.1 (mem_of_mem_erase hi)⟩
  · obtain ⟨h, hh, rfl⟩ := mem_image.1 (mem_of_mem_erase hi)
    exact mem_range.2 ((Nat.div_le_div_right (mem_range.1 (hP hh)).le).lt_of_ne (ne_of_mem_erase hi))
  · have := pred_card_le_card_erase (s := P.image (· / 4)) (a := r / 4)
    refine (card_le_mul_card_image (f := (· / 4)) P 4 fun i _ => ?_).trans (by omega)
    exact (card_le_card (t := Ico (4 * i) (4 * i + 4)) fun h hh => mem_Ico.2 (by have := (mem_filter.1 hh).2; omega)).trans (by simp)

/-- A typical key is list recoverable. -/
theorem Typical.listRecoverable {key : Fin r → G → G} (typical : Typical (path key) r Ξ) [NeZero Ξ]
    (hΞ : Fintype.card G ^ 2 < 2 ^ Ξ) {Δ : ℝ} (hΔ : loss r Ξ ≤ Δ) : ListRecoverable key Δ := by
  intro m P T hP lists
  have N_eq : Fintype.card (G × G) = Fintype.card G ^ 2 := by rw [Fintype.card_prod, sq]
  have B_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have one_le : 1 ≤ Δ := (Nat.one_le_cast.2 (show 0 < loss r Ξ by
    have := Nat.pos_of_neZero Ξ; unfold loss colours; positivity)).trans hΔ
  have direct {d : ℝ} (h : #T ≤ Fintype.card G ^ 2 * d) (hd : d ≤ (m / Fintype.card G : ℝ) ^ (#P / 24 : ℝ)) :
      #T ≤ Δ * max (m : ℝ) ((Fintype.card G : ℝ) ^ 2 * (m / Fintype.card G : ℝ) ^ (#P / 24 : ℝ)) :=
    (le_max_of_le_right (h.trans (by gcongr))).trans (le_mul_of_one_le_left (by positivity) one_le)
  have all : (#T : ℝ) ≤ Fintype.card G ^ 2 * 1 := by rw [mul_one]; exact_mod_cast N_eq ▸ card_le_univ T
  obtain rfl | ⟨h, hh⟩ := P.eq_empty_or_nonempty
  · exact direct all (by simp)
  have exponent : (0 : ℝ) ≤ #P / 24 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  obtain dense | sparse := le_total 1 (m / Fintype.card G : ℝ)
  · exact direct all (Real.one_le_rpow dense exponent)
  obtain few | many := le_or_gt #P 24
  · -- One list is enough.
    have one := (unif (G × G)).pr_mono fun x (hx : x ∈ T) => mem_image_of_mem (path key · h) hx
    rw [pr_unif_mem, pr_path_mem, N_eq, Nat.cast_pow, div_le_iff₀' (by positivity)] at one
    exact direct one ((div_le_div_of_nonneg_right (Nat.cast_le.2 (lists h hh)) B_pos.le).trans ((Real.rpow_one _).ge.trans
      (Real.rpow_le_rpow_of_exponent_ge' (by positivity) sparse exponent
        (div_le_one_of_le₀ (by exact_mod_cast few) (by norm_num)))))
  obtain ⟨S, inside, count, meets⟩ := exists_blocks_meeting hP
  have power (n : ℕ) : ((m / Fintype.card G : ℝ) ^ (1 / 6 : ℝ)) ^ n = (m / Fintype.card G : ℝ) ^ (1 / 6 * n : ℝ) :=
    (Real.rpow_mul_natCast (by positivity) _ n).symm
  have bound := typical.card_le (T := T) (m := m) (e := (m / Fintype.card G : ℝ) ^ (1 / 6 : ℝ)) (N_eq ▸ hΞ) (by positivity)
    (Real.rpow_le_one (by positivity) sparse (by norm_num)) (by rw [power]; norm_num) (by omega) inside
    fun i hi => (meets i hi).imp fun h hh => ⟨hh.2, lists h hh.1⟩
  rw [power, N_eq, Nat.cast_pow] at bound
  refine bound.trans (mul_le_mul hΔ (max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity) (by linarith))
  have : (#P : ℝ) ≤ 4 * (#S + 1) := by exact_mod_cast count
  exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) sparse exponent (by push_cast; linarith)

end ListRecovery

open ListRecovery in
/-- **Almost every key is list recoverable**, with a loss that is a power of `b`. -/
theorem most_keys_listRecoverable (r : ℕ) : ∃ k : ℕ, ∀ c : ℕ, ∀ᶠ b : ℕ in atTop,
    ((unif (Fin r → Word b → Word b)).pr fun key => ¬ListRecoverable key ((b : ℝ) ^ k)) ≤ 1 / ((2 : ℝ) ^ b) ^ c := by
  obtain ⟨k, hk⟩ := Shared.polyBounded_iff_eventually.1
    (show Shared.PolyBounded fun b => loss r (4 * b ^ 2) by unfold loss colours gap; fun_prop)
  refine ⟨k, fun c => ?_⟩
  have leaves : ∀ᶠ b : ℕ in atTop, 16 * (1 + r * 2 ^ b) ≤ 2 ^ b ^ 2 := by growth
  have rare : ∀ᶠ b : ℕ in atTop, ((r * 2 ^ b) ^ 2 + r) * (1 / 2 : ℝ) ^ b ^ 2 ≤ 1 / ((2 : ℝ) ^ b) ^ c := by growth
  filter_upwards [hk, leaves, rare, eventually_ge_atTop 2] with b small leaves rare two
  have card : Fintype.card (Word b) = 2 ^ b := by simp
  have : NeZero (4 * b ^ 2) := ⟨by positivity⟩
  calc _ ≤ (unif (Fin r → Word b → Word b)).pr fun key => ¬Typical (path key) r (4 * b ^ 2) :=
        Law.pr_mono _ fun key => mt fun typical => typical.listRecoverable
          (by rw [card, ← pow_mul]; exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)) (mod_cast small)
    _ ≤ _ := pr_not_typical_le (by nlinarith) (card ▸ leaves)
    _ ≤ _ := by rwa [card, Nat.cast_pow, Nat.cast_ofNat]

/-- In particular, the loss is below any power of `B`. -/
theorem most_keys_listRecoverable_rpow (r c : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ b : ℕ in atTop,
    ((unif (Fin r → Word b → Word b)).pr fun key => ¬ListRecoverable key (((2 : ℝ) ^ b) ^ δ)) ≤ 1 / ((2 : ℝ) ^ b) ^ c := by
  obtain ⟨k, hk⟩ := most_keys_listRecoverable r
  filter_upwards [hk c, show ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ k ≤ ((2 : ℝ) ^ b) ^ δ by growth] with b rare small
  exact (Law.pr_mono _ fun key => mt (·.mono small)).trans rare

end FeistelBeyondBirthday
