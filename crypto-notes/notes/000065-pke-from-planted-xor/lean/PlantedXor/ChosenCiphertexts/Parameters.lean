import PlantedXor.Attackers.Transfer
import PlantedXor.ChosenCiphertexts.SessionKey
import PlantedXor.NoisyRows
import PlantedXor.Scheme.Digits

/-!
# The sizes of the second scheme

Every size is a constant power of one number `q`, a power of two that is a little larger than the security parameter.
Secrets have weight `q`.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Shared

variable {δ : ℝ} {top : ℕ}

/-! ## One digit -/

/-- The number `q` at the security parameter `n`. -/
def digitAt (n : ℕ) : ℕ := 2 ^ (digitFor 1 n + 3)

theorem ptime_digitAt : PTime enc digitAt := ((ptime_two_pow_digitFor 1).mulNat (.const 8)).congr fun _ => pow_add 2 _ 3

theorem eight_le_digitAt (n : ℕ) : 8 ≤ digitAt n := Nat.pow_le_pow_right two_pos (Nat.le_add_left 3 _)

theorem digitAt_pos (n : ℕ) : 0 < digitAt n := Nat.two_pow_pos _

theorem le_digitAt (n : ℕ) : n ≤ digitAt n :=
  (le_pow_digitFor one_pos n).trans ((pow_one _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ 3)))

/-- The digit is the one that goes with the security parameter. -/
def Along (x : Sizes) : Prop := digitAt x.n = 2 ^ x.u

theorem Tabled.digitAt_eq (a : Tabled δ top Along) : digitAt a.sizes.n = q a := a.good

/-- Two ensembles that are connected along such sizes are indistinguishable, for either kind of attacker. -/
theorem Connected.ensembles {Y : ℕ → Type} [∀ n, Coded (Y n)] [∀ n, Bits (Y n)] [∀ n, Coded (Idx (Y n))]
    {μ ν : ∀ n, Law (Y n)} (h : Connected δ top Along (fun x => μ x.n) fun x => ν x.n) (pos : 0 < δ) (lt : δ < 1)
    (hY : PSpace enc Y) : ∃ α : ℝ, 0 < α ∧ α < δ / 2 ∧
      (Assumption δ α → Indistinguishable μ ν) ∧ (UniformAssumption δ α → UniformlyIndistinguishable μ ν) := by
  let x (n : ℕ) : Sizes := ⟨digitFor 1 n + 3, n, 0, digitAt n, 0, 0⟩
  have small := polyBounded_of_pbound ptime_digitAt.pbound
  obtain ⟨c, total⟩ := polyBounded_iff_eventually.1 ((small.add .id).add small)
  have near : ∀ᶠ n in atTop, (x n).Near (c + 1) n := (total.and (eventually_gt_atTop 0)).mono fun n h =>
    ⟨(le_digitAt n).trans (Nat.le_self_pow c.succ_ne_zero _), le_rfl, h.1.trans (Nat.pow_le_pow_right h.2 c.le_succ)⟩
  obtain ⟨α, hα, half, circuits, algorithms⟩ := exists_exponent pos
    ((Connected.polynomially h pos lt (hY.pull _ Tabled.ptime_n) (c + 1)).and (Connected.uniformly h pos lt (c + 1)))
  exact ⟨α, hα, half, fun hard => (circuits hard).imp (near.mono fun n near _ _ all => all (x n) rfl near),
    fun hard => (algorithms hard x (fun _ => rfl) (fun _ => Nat.succ_pos _) near).uniformly⟩

/-! ## The array -/

/-- The shapes `S n` can be computed, decryption never errs at them, and Theorem 10.1 covers the whole height of the
array. -/
structure Suitable (δ : ℝ) (S : ℕ → Shape) : Prop where
  computed : PTime enc S
  weight : ∀ n, (S n).t = digitAt n
  side : ∀ n, (S n).t ≤ (S n).J
  low : ∀ n, (4 * (S n).t + 2) * (S n).r < (S n).n
  rows : ∀ᶠ top in atTop, ∀ m : Tabled δ top Along → ℕ, PTime code m → (∀ a, m a ≤ Fintype.card (S a.sizes.n).Rows) →
    RowsLookUniform (fun a : Tabled δ top Along => (S a.sizes.n).n) (fun a => (S a.sizes.n).J) m
      (fun a => (S a.sizes.n).t) fun a => (S a.sizes.n).r

/-- An array with `q ^ k` columns of matrices with `l + 3` digits. -/
abbrev tallShape (k l q : ℕ) : Shape := ⟨q ^ (l + 3), q ^ k, q, q ^ l⟩

theorem card_rows_le {k l q : ℕ} (hq : 4 ≤ q) (hk : 3 ≤ k) : Fintype.card (tallShape k l q).Rows ≤ q ^ (2 * k) := by
  have pos : 0 < q ^ k := by positivity
  calc _ = q ^ k + (q * q + q) * q ^ k + q * q := by simp
    _ ≤ (1 + q + 2 * (q * q)) * q ^ k := by nlinarith
    _ ≤ q ^ 3 * q ^ k := by gcongr; nlinarith [Nat.mul_le_mul_right (q * q) hq]
    _ ≤ q ^ k * q ^ k := by gcongr
    _ = _ := by ring

theorem tallShape_low {l q : ℕ} (hq : 8 ≤ q) : (4 * q + 2) * q ^ l < q ^ (l + 3) := by
  rw [add_comm l, pow_add]
  gcongr
  nlinarith [Nat.mul_le_mul_right (q * q) hq]

/-- Theorem 10.1 covers the whole height of such an array. -/
theorem exists_tallShape (D : ℕ) (pos : 0 < D) : ∃ k l, 0 < k ∧ ∀ (α : Type) [Setting D α] (Q m : α → ℕ),
    l + 3 < longest α → (∀ a, Q a = q a) → PTime code m → (∀ a, m a ≤ Fintype.card (tallShape k l (Q a)).Rows) →
    RowsLookUniform (Q · ^ (l + 3)) (Q · ^ k) m Q (Q · ^ l) := by
  obtain ⟨k, alike⟩ := eventually_atTop.1 (noisyRows_alike D (32 * D) 3 (by omega))
  have large := Nat.le_mul_of_pos_left (k + 3) pos
  obtain ⟨l, eq⟩ : ∃ l, l + 3 = 32 * (D * (k + 3)) := ⟨32 * (D * (k + 3)) - 3, by omega⟩
  refine ⟨k + 3, l, by omega, fun α _ Q m admissible same hm le => ?_⟩
  obtain rfl : Q = fun a => q a := funext same
  have room := Nat.le_mul_of_pos_left (longest α) pos
  refine alike (l + 3) (by omega) α _ _ m _ _ (by omega) (by ptime) (by ptime) hm (by ptime) (by ptime)
    ((eventually_le_q 4).mono fun a four => ?_)
  rw [show (l + 3) / (16 * D) = 2 * (k + 3) from Nat.div_eq_of_eq_mul_right (by omega) (by rw [eq]; ring),
    show (l + 3) / (32 * D) = k + 3 from Nat.div_eq_of_eq_mul_right (by omega) (by rw [eq]; ring)]
  exact ⟨le_rfl, (le a).trans (card_rows_le four (by omega)), le_rfl, fun w => summands_le w a,
    (Nat.mul_le_mul_right _ (two_le_q a)).trans ((sq _).ge.trans (q_pow_le a (by omega))), le_rfl⟩

theorem exists_suitable (δ : ℝ) : ∃ S, Suitable δ S := by
  obtain ⟨k, l, hk, rows⟩ := exists_tallShape (ratio δ) (two_pos.trans_le (two_le_ratio δ))
  have power := ptime_digitAt.powConst
  have computed := (power (l + 3)).pair ((power k).pair (ptime_digitAt.pair (power l)))
  refine ⟨fun n => tallShape k l (digitAt n), computed, fun _ => rfl, fun n => ?_, fun n => ?_, ?_⟩
  · exact Nat.le_self_pow hk.ne' (digitAt n)
  · exact tallShape_low (eight_le_digitAt n)
  · filter_upwards [eventually_gt_atTop (l + 3)] with top admissible m hm le
    exact rows (Tabled δ top Along) (fun a => digitAt a.sizes.n) m admissible Tabled.digitAt_eq hm le

/-! ## The table -/

/-- With enough strings in the table, the XOR of `q` of them supplies a tag and a session key of any polynomial lengths.
The position of a string can still be written with `q` bits. -/
theorem exists_table (δ : ℝ) {g L t : ℕ → ℕ} (hg : PTime enc g) (hL : PTime enc L) (weight : ∀ n, t n = digitAt n) :
    ∃ M : ℕ → ℕ, PTime enc M ∧ (∀ n, t n ≤ M n) ∧ ∀ᶠ top in atTop,
      (∀ᶠ a in large (Tabled δ top Along), M a.sizes.n < 2 ^ t a.sizes.n) ∧
      Connected δ top Along (fun x => plantedSum (Str (g x.n) × Str (L x.n)) (M x.n) (t x.n)) fun _ => unif _ := by
  obtain rfl : t = digitAt := funext weight
  obtain ⟨w, short⟩ := PBound.exists_le_pow (m := fun n => g n + L n) (n := digitAt)
    ((hg.pbound.add hL.pbound).pull_of_size (fun n => n)
      ((PTime.pbound (n := digitAt) PTree.self).of_le le_digitAt).size_enc_nat)
    fun n => le_trans (by omega) (eight_le_digitAt n)
  obtain ⟨q₀, named⟩ : ∃ q₀, ∀ q ≥ q₀, q ^ (ratio δ * (w + 1)) + q < 2 ^ q := by growth
  have hM : PTime enc fun n => digitAt n ^ (ratio δ * (w + 1)) + digitAt n :=
    (ptime_digitAt.powConst _).addNat ptime_digitAt
  refine ⟨_, hM, fun _ => Nat.le_add_left _ _, (eventually_gt_atTop w).mono fun top admissible =>
    ⟨(eventually_le_q q₀).mono fun a large => named _ (a.digitAt_eq ▸ large), ?_⟩⟩
  have at_n {f : ℕ → ℕ} (hf : PTime enc f) : PTime code fun a : Tabled δ top Along => f a.sizes.n := hf.pull _ Tabled.ptime_n
  exact largerTable_alike (w := w)
    (.fin (at_n hg) (.of_forall fun a => a.digitAt_eq ▸ (Nat.le_add_right _ _).trans (short _)))
    (.fin (at_n hL) (.of_forall fun a => a.digitAt_eq ▸ (Nat.le_add_left _ _).trans (short _))) admissible (at_n hM)
    (at_n ptime_digitAt) fun a => a.digitAt_eq ▸ ⟨le_rfl, le_rfl⟩

end PlantedXor
