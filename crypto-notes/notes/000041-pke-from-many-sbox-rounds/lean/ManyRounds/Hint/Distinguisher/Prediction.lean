import Foundations.Prob.Part
import ManyRounds.Hint.Receiver.Decides

/-! # No short list of predictions contains a right one

A prediction consists of a large set of plaintexts and a property that all their ciphertexts are to have. We can check it
on J unused pools of known pairs. A right prediction passes unless some pool misses the set. If the pairs are uniform, each
prediction passes with probability at most 2^(-J). -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical Observer Observer.Decides

variable {B J n c e : ℕ} [IsBase B] {Ω Ω' α κ X : Type} [Bits α] [Fintype X] [Nonempty X]

/-- The pool has a plaintext in the set S, and all such plaintexts have a ciphertext with the property φ. -/
def Confirms (S : X → F2) (φ : X → Prop) (pool : Fin n → X × X) : Prop :=
  (∃ k, S (pool k).1 = 1) ∧ ∀ k, S (pool k).1 = 1 → φ (pool k).2

theorem uniform_pool_confirms (S : X → F2) (φ : X → Prop) : (unif (Fin n → X × X)).pr (Confirms S φ) ≤ (unif X).pr φ := by
  rw [← law_bijective (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) fun _ => X).symm.bijective, pr_law, pr_unif_prod]
  refine Law.ex_le_const _ fun p => ?_
  by_cases member : ∃ k, S (p k) = 1
  · obtain ⟨k, member⟩ := member
    rw [← law_apply (K := fun _ : Fin n => X) k, pr_law]
    exact Law.pr_mono _ fun _ confirms => confirms.2 k member
  · exact Law.ex_le_const _ fun _ => (ite_eq_right fun confirms => member confirms.1).le.trans (Law.pr_nonneg _ _)

/-- A pool in which we expect m members of a set misses it with probability at most 1/m. -/
theorem pool_misses {S : X → F2} {m : ℕ} (large : m * Fintype.card X ≤ n * #(univ.filter fun p => S p = 1)) :
    m * (unif (Fin n → X)).pr (fun pool => ∀ k, ¬S (pool k) = 1) ≤ 1 := by
  rw [pr_unif_forall fun p => ¬S p = 1, Law.pr_not, Fintype.card_fin]
  have expected : (m : ℝ) ≤ n * (unif X).pr fun p => S p = 1 := by
    rw [pr_unif, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    exact_mod_cast large
  have nonneg := (unif X).pr_nonneg fun p => S p = 1
  have le_one := sub_nonneg.2 ((unif X).pr_le_one fun p => S p = 1)
  generalize ((unif X).pr fun p => S p = 1) = q at *
  calc m * (1 - q) ^ n ≤ (1 + q) ^ n * (1 - q) ^ n :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (one_add_mul_le_pow (by linarith) n)) (pow_nonneg le_one n)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) le_one) (by linarith [mul_nonneg nonneg nonneg])

theorem real_pools_confirm {S : X → F2} {φ : X → Prop} {E : X → X} (right : ∀ p, S p = 1 → φ (E p))
    (large : 20 * J * Fintype.card X ≤ n * #(univ.filter fun p => S p = 1)) :
    19 / 20 ≤ (unif (Fin J → Fin n → X)).pr fun pools => ∀ v, Confirms S φ fun k => (pools v k, E (pools v k)) := by
  have some_miss := (unif (Fin J → Fin n → X)).pr_exists_le_card_mul_const (E := fun v pools => ∀ k, ¬S (pools v k) = 1)
    (p := (unif (Fin n → X)).pr fun pool => ∀ k, ¬S (pool k) = 1)
    fun v => by rw [← law_apply (K := fun _ : Fin J => Fin n → X) v, pr_law]
  have one_miss := pool_misses large
  rw [Fintype.card_fin] at some_miss
  push_cast at one_miss
  refine le_trans ?_ (Law.pr_mono _ (E := fun pools => ¬∃ v, ∀ k, ¬S (pools v k) = 1) fun pools none v =>
    ⟨by_contra fun miss => none ⟨v, fun k h => miss ⟨k, h⟩⟩, fun k => right _⟩)
  rw [Law.pr_not]
  linarith

variable [Bits X] [AddCommGroup X] [LinearBits X]

/-- An observer can recognize a short string that it sees. -/
theorem decides_seen_value {O : Observer B Ω α} [IsSmall B X e] (f : α → X) (x : X) (wires : IsProj f := by fun_prop) :
    O.Decides e fun ω => f (O.sees ω) = x :=
  ⟨⟨_, ((hasCirc_eq_const x).comp_proj wires).mono
    (Nat.lt_two_pow_self.le.trans (card_eq_two_pow_len.symm.le.trans (IsSmall.card_le B X))), fun _ _ => rfl⟩⟩

variable [Fintype κ] [IsSmall B X 1] [IsSmall B (Fin J) 1] [IsSmall B (Fin n) 1] [IsSmall B κ e]

variable (B J n) in
theorem exists_check (φ : κ → X → Prop) : ∃ check : (κ → X → F2) × (Fin J → Fin n → X × X) → F2,
    HasCirc check (B ^ (e + 30)) ∧ ∀ x, check x = 1 ↔ ∃ g, ∀ v, Confirms (x.1 g) (φ g) (x.2 v) := by
  let O : Observer B ((κ → X → F2) × (Fin J → Fin n → X × X)) _ := ⟨fun _ => True, fun x => x⟩
  have plaintext (v k p) : O.Decides 1 fun x => (x.2 v k).1 = p := decides_seen_value (O := O) (fun x => (x.2 v k).1) p
  have ciphertext (v k y) : O.Decides 1 fun x => (x.2 v k).2 = y := decides_seen_value (O := O) (fun x => (x.2 v k).2) y
  have set (g p) : O.Decides 0 fun x => x.1 g p = 1 := seen (O := O) (fun x => x.1 g p) fun _ => (bitOf_bit_eq_one _).symm
  have member (g v k) := cases (plaintext v k) (set g)
  have accepts : O.Decides (e + 30) fun x => ∃ g, ∀ v, Confirms (x.1 g) (φ g) (x.2 v) :=
    (any fun g => all fun v => (any (member g v)).and
      (all fun k => connective (· → ·) (member g v k) (property (ciphertext v k) (φ g)))).mono
  obtain ⟨check, size, right⟩ := accepts.writes.computes
  exact ⟨check, size, fun x => by rw [show check x = _ from right x trivial, bitOf_eq_one]⟩

/-- Suppose that J pools of known pairs look uniform, even given some data. Then circuits that read the data make a right
prediction at most half of the time, even if there are polynomially many of them. -/
theorem predictions_fail [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {Z : ℕ} {data : Ω → α} {data' : Ω' → α}
    {E : Ω → X → X} (secure : (law fun ω : Ω × (Fin J → Fin n → X) => (data ω.1, fun v k => (ω.2 v k, E ω.1 (ω.2 v k))))
      ≈[(Z + 1) * B ^ (e + 30), 7 / 20] law fun ω : Ω' × (Fin J → Fin n → X × X) => (data' ω.1, ω.2))
    {set : κ → α → X → F2} (size : ∀ g, HasCirc (set g) Z) {φ : κ → X → Prop} (rare : ∀ g, (unif X).pr (φ g) ≤ 1 / 2)
    (few : 20 * Fintype.card κ ≤ 2 ^ J) :
    (unif Ω).pr (fun ω => ∃ g, (∀ p, set g (data ω) p = 1 → φ g (E ω p)) ∧
      20 * J * Fintype.card X ≤ n * #(univ.filter fun p => set g (data ω) p = 1)) ≤ 1 / 2 := by
  obtain ⟨check, check_size, accepts⟩ := exists_check B J n φ
  have test : HasCirc (fun x : α × (Fin J → Fin n → X × X) => check (fun g => set g x.1, x.2))
      ((Z + 1) * B ^ (e + 30)) := by
    refine (check_size.comp ((HasCirc.pi_const (δ := fun _ : κ => X → F2)
      fun g => (size g).comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0)))).mono ?_
    have := Nat.mul_le_mul_right Z ((IsSmall.card_le B κ).trans (IsBase.pow_le (Nat.le_add_right e 30)))
    rw [Nat.succ_mul, Nat.mul_comm Z]
    omega
  have close := (abs_le.1 (secure _ test)).2
  simp only [pr_law, accepts, pr_unif_prod] at close
  have ideal (sets : κ → X → F2) :
      (unif (Fin J → Fin n → X × X)).pr (fun pools => ∃ g, ∀ v, Confirms (sets g) (φ g) (pools v)) ≤ 1 / 20 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := (1 / 2) ^ J) fun g => ?_).trans ?_
    · rw [pr_unif_forall (Confirms (sets g) (φ g)), Fintype.card_fin]
      exact pow_le_pow_left₀ (Law.pr_nonneg _ _) ((uniform_pool_confirms _ _).trans (rare g)) J
    · have : (20 : ℝ) * Fintype.card κ ≤ 2 ^ J := by exact_mod_cast few
      rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
  have real := (sub_le_iff_le_add.1 close).trans
    (add_le_add le_rfl ((unif Ω').ex_le_const fun ω => ideal (set · (data' ω))))
  refine le_trans (le_trans ((unif Ω).ex_mono fun ω => ?_) (Law.ex_const_mul _ (20 / 19) _).le)
    ((mul_le_mul_of_nonneg_left real (by norm_num)).trans (by norm_num))
  split
  · next right =>
    obtain ⟨g, right, large⟩ := right
    refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      ((real_pools_confirm right large).trans (Law.pr_mono _ fun _ confirms => ?_)) (by norm_num))
    exact ⟨g, confirms⟩
  · exact mul_nonneg (by norm_num) (Law.pr_nonneg _ _)

end ManyRounds.Receiver
