import Validator.ValidatorProofs.Sim
import Validator.ValidatorProofs.Unif
import Validator.ValidatorProofs.Dual
import Validator.ValidatorParts.Back
import RowLevels.TowerSoundness
/-! Cubes as numbers, tensors, coins; sum rounds and the switch. -/
open Finset Module PolyMultLevels Polynomial
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator.SealLevels
open XP _root_.Seal
def tenN (p q : ℕ → F) (n i : ℕ) : F := ∏ b ∈ range n, if i.testBit b then q b else p b
def eqN (y : ℕ → F) := tenN (fun b => 1 - y b) y
theorem eqt_N (q) {n i} (h : i < 2 ^ n) : (eqt q 1 n)[i]! = eqN q n i := (eqt_get _ _ h).trans (one_mul _)
theorem tens_N (p q) {n i} (h : i < 2 ^ n) : (tens p q 1 n)[i]! = tenN p q n i := (tens_get _ _ _ h).trans (one_mul _)
theorem tenN_congr {p q p' q' : ℕ → F} {n} (i) (h : ∀ b < n, p b = p' b ∧ q b = q' b) : tenN p q n i = tenN p' q' n i :=
  prod_congr rfl fun b m => by rw [(h b (mem_range.1 m)).1, (h b (mem_range.1 m)).2]
theorem tenN_add (p q m n i) : tenN p q (m + n) i = tenN p q m (i % 2 ^ m) * tenN (fun b => p (m + b)) (fun b => q (m + b)) n (i / 2 ^ m) := by
  rw [tenN, prod_range_add]
  congr 1 <;> refine prod_congr rfl fun b h => ?_
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.1 h), Bool.true_and]
  · rw [Nat.testBit_div_two_pow, add_comm b]
theorem eqN_add (y m n i) : eqN y (m + n) i = eqN y m (i % 2 ^ m) * eqN (fun b => y (m + b)) n (i / 2 ^ m) := tenN_add ..
theorem tenN_mul (p q p' q' n i) : tenN p q n i * tenN p' q' n i = tenN (fun b => p b * p' b) (fun b => q b * q' b) n i := by
  simp only [tenN, ← prod_mul_distrib]; exact prod_congr rfl fun b _ => by split <;> rfl
theorem tenN_pow (p q n i e) : tenN p q n i ^ e = tenN (fun b => p b ^ e) (fun b => q b ^ e) n i := by
  simp only [tenN, ← prod_pow]; exact prod_congr rfl fun b _ => by split <;> rfl
theorem sum_mul_range {M : Type} [AddCommMonoid M] (a : ℕ) (f : ℕ → M) : ∀ b, ∑ i ∈ range (a * b), f i = ∑ j ∈ range b, ∑ u ∈ range a, f (a * j + u)
  | 0 => by simp
  | b + 1 => by rw [Nat.mul_succ, sum_range_add, sum_mul_range a f b, sum_range_succ]
theorem mod_of {a j u : ℕ} (h : u < a) : (a * j + u) % a = u := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem div_of {a j u : ℕ} (h : u < a) : (a * j + u) / a = j := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]
theorem sum_ten (p q) : ∀ n, ∑ i ∈ range (2 ^ n), tenN p q n i = ∏ b ∈ range n, (p b + q b)
  | 0 => by simp [tenN]
  | n + 1 => by
    rw [pow_succ, sum_mul_range, prod_range_succ, ← sum_ten p q n, sum_congr rfl fun j _ => sum_congr rfl fun u h => by
      rw [tenN_add, mod_of (mem_range.1 h), div_of (mem_range.1 h)]]
    simp [sum_range_succ, ← sum_mul, mul_add, tenN]
def cubeE (n : ℕ) : Cube n ≃ Fin (2 ^ n) := ⟨fun b => ⟨Nat.ofBits b, Nat.ofBits_lt_two_pow b⟩, fun i b => i.1.testBit b,
  fun b => funext fun i => Nat.testBit_ofBits_lt b _ i.2, fun i => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt i.2))⟩
theorem sum_ofBits {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) : ∑ b : Cube n, f (Nat.ofBits b) = ∑ i ∈ range (2 ^ n), f i :=
  ((cubeE n).sum_comp fun i => f i).trans (sum_range f).symm
theorem ofFn_get {α : Type} [Inhabited α] {n} (x : Fin n → α) {i} (h : i < n) : (Array.ofFn x)[i]! = x ⟨i, h⟩ := by
  rw [getElem!_pos _ _ (by simpa)]; exact Array.getElem_ofFn _
theorem eqw_N {n} {ξ : Fin n → F} {y : ℕ → F} (h : ∀ i : Fin n, y i = ξ i) (b : Cube n) : eqw ξ b = eqN y n (Nat.ofBits b) := by
  rw [eqN, tenN, prod_range]; exact prod_congr rfl fun i _ => by rw [Nat.testBit_ofBits_lt b _ i.2, h]
theorem eqw_A {n} (ξ : Fin n → F) (b : Cube n) : eqw ξ b = eqN ((Array.ofFn ξ)[·]!) n (Nat.ofBits b) := eqw_N (fun i => ofFn_get ξ i.2) b
theorem lt_lg {i n} (h : i < n) : i < 2 ^ lg n := h.trans_le (lg_eq n ▸ Nat.le_pow_clog one_lt_two n)
/-- Admitted coins are read back from what p makes of them. -/
theorem Pr_emb {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {ok : α → Prop} (p : α → β) (s : β → α) (hs : Function.Injective s)
    (h : ∀ a, ok a → s (p a) = a) (E : β → Prop) : Pr (fun a => ok a ∧ E (p a)) ≤ Pr E := by
  unfold Pr
  gcongr ?_ / ?_
  · exact_mod_cast card_le_card_of_injOn p (fun a m => by simp at m ⊢; exact m.2) fun a m b m' e => by
      simp at m m'; rw [← h a m.1, e, h b m'.1]
  · exact_mod_cast Fintype.card_le_of_injective s hs
variable {W : Type} [AddCommGroup W] [Module F W]
theorem sim_cube : ∀ n i (w : Cube n → Dual F W) v v', v' = v → Sim (rounds (fun _ => sumr id) n i v') (cubeRounds n w v)
    fun a o => a = (List.ofFn o.1, o.2.2) ∧ o.2.1 = mle w o.1
  | 0, _, w, _, _, rfl => .pure ⟨rfl, by simp [mle_zero]; exact congrArg w (Subsingleton.elim _ _)⟩
  | n + 1, i, w, _, v, rfl => .send fun m _ => .msg ⟨C m[0]! + C (v + m[1]!) * X + C m[1]! * X ^ 2, by compute_degree, by
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; linear_combination (m[0]! + m[1]!) * CharTwo.two_eq_zero (R := F)⟩ <|
    .one Function.bijective_id (lab_le (d := 2) (by decide)) fun x => by
      dsimp only [XP.bind]
      refine Sim.bind (sim_cube n (i + 1) _ _ (m[0]! + x[0]! * (v + m[1]! + x[0]! * m[1]!)) (by
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, id]; ring)) fun a o h => .pure ⟨by simp [h.1], ?_⟩
      rw [mle_succ, h.2]
      exact congrArg₂ _ (funext fun b => (AffineMap.lineMap_apply_module _ _ _).symm) rfl
theorem sim_sums (n) (w : Cube n → Dual F W) {v v'} (e : v' = v) :
    Sim (XL.sums n v') (cubeRounds n w v) fun a o => a = (.ofFn o.1, o.2.2) ∧ o.2.1 = mle w o.1 :=
  (sim_cube n 0 w v v' e).bindL fun _ _ h => .pure ⟨by simp [h.1], h.2⟩
theorem sim_switch : ∀ m e q (s : ℕ → Dual F W) v v', q = 2 ^ e → v' = v → Sim (switch m e v') (BlockRowFolds.switch m q s v)
    fun a o => a.2 = o.2 ∧ o.1 = ∑ i ∈ range (2 ^ m), a.1[i]! • s i
  | 0, _, _, _, _, _, _, rfl => .pure ⟨rfl, by simp⟩
  | m + 1, e, _, s, _, v, rfl, rfl => .send fun a _ => .msg a[0]! <| .one Function.bijective_id (by simpa using lab_le (d := 1) (b := 5) le_rfl) fun x => by
    refine Sim.bindL (sim_switch m (e * 2) _ _ _ _ (pow_mul _ _ _).symm (by rw [CharTwo.sub_eq_add, frob_eq]; rfl)) fun r o h => .pure ⟨h.1, ?_⟩
    rw [h.2, pow_succ' 2 m, sum_mul_range]
    refine sum_congr rfl fun i l => ?_
    have := mem_range.1 l
    rw [sum_range_succ, sum_range_one, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega), div_of (by decide),
      div_of (by decide), frob_eq, pow_mul 2 e, smul_add, smul_smul, add_zero]; rfl
end ByteValidator.SealLevels
