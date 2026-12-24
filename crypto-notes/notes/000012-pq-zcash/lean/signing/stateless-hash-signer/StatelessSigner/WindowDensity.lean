import StatelessSigner.ParameterSet
import HashSignerSecurity.RomLens
/-! The density of the windowed set, and the chance that a search fails. -/
open Finset BigOperators
set_option exponentiation.threshold 30000
namespace HashSigs.ConcreteParams
open HashSigs.Cover
def okAt (i s x : ℕ) : Prop := 0 < x → base (s + x - 1) ≤ i ∧ i < base (s + x - 1) + 15
instance (i s x) : Decidable (okAt i s x) := by unfold okAt; infer_instance
/-- Number of windowed digit strings of length n with sum s. -/
def F : ℕ → ℕ → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => ∑ x : Fin 4, if x.1 ≤ s ∧ okAt n (s - x) x then F n (s - x) else 0
def step (n : ℕ) (r : List ℕ) : List ℕ := (List.range 72).map fun s =>
  ∑ x : Fin 4, if x.1 ≤ s ∧ okAt n (s - x) x then r.getD (s - x) 0 else 0
def row : ℕ → List ℕ
  | 0 => (List.range 72).map fun s => if s = 0 then 1 else 0
  | n + 1 => step n (row n)
theorem row_eq (n s) (h : s < 72) : (row n).getD s 0 = F n s := by
  induction n generalizing s with
  | zero => simp [row, F, h]
  | succ n ih =>
    simp only [row, step, F]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    exact sum_congr rfl fun x _ => by rw [ih _ (by omega)]
def ext {n} (a : Fin n → Fin 4) (i : ℕ) : ℕ := if h : i < n then a ⟨i, h⟩ else 0
def good (n s : ℕ) (d : ℕ → ℕ) : Prop := ∑ i ∈ range n, d i = s ∧ ∀ i < n, okAt i (∑ j ∈ range i, d j) (d i)
theorem good_congr {n s d d'} (h : ∀ i < n, d i = d' i) : good n s d ↔ good n s d' := by
  have : ∀ i ≤ n, ∑ j ∈ range i, d j = ∑ j ∈ range i, d' j := fun i hi =>
    sum_congr rfl fun j hj => h j (by have := mem_range.1 hj; omega)
  unfold good
  rw [this n le_rfl]
  exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [this i hi.le, h i hi]
open Classical in
theorem count (n s) : ∑ a : Fin n → Fin 4, (if good n s (ext a) then 1 else 0) = F n s := by
  induction n generalizing s with
  | zero => simp [good, F, eq_comm]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, F]
    refine sum_congr rfl fun x _ => ?_
    have : ∀ a : Fin n → Fin 4, good (n + 1) s (ext ((Fin.snocEquiv fun _ => Fin 4) (x, a))) ↔
        (x.1 ≤ s ∧ okAt n (s - x) x) ∧ good n (s - x) (ext a) := by
      intro a
      have e1 : ∀ i < n, ext a i = ext ((Fin.snocEquiv fun _ => Fin 4) (x, a)) i := by
        intro i hi
        simp [ext, hi, hi.le, Fin.snoc, Fin.snocEquiv]
      have e2 : ext ((Fin.snocEquiv fun _ => Fin 4) (x, a)) n = x := by
        simp [ext, Fin.snoc, Fin.snocEquiv]
      rw [good_congr e1]
      generalize ext ((Fin.snocEquiv fun _ => Fin 4) (x, a)) = d at *
      simp only [good, sum_range_succ, Nat.forall_lt_succ_right, e2]
      constructor
      · rintro ⟨rfl, a, b⟩; exact ⟨⟨by omega, by simpa using b⟩, by omega, a⟩
      · rintro ⟨⟨a, b⟩, c, e⟩; exact ⟨by omega, e, c ▸ b⟩
    simp only [this]
    split_ifs with h
    · simp only [h, true_and, ih]
    · simp [h]
theorem F_val : 7255 * 2 ^ 118 ≤ 10000 * F 64 71 ∧ 10000 * F 64 71 ≤ 7257 * 2 ^ 118 := by
  rw [← row_eq _ _ (by omega)]; decide +kernel
theorem dens_eq : pr (fun y => win y = true) = F 64 71 / 2 ^ 128 := by
  classical
  let φ : By 16 → Fin 64 → Fin 4 := fun y i => ⟨digit y i, Nat.lt_succ_of_le (par.digit_le y i)⟩
  have hb : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2
    ⟨fun y y' h => par.digit_inj y y' fun i hi => congrArg Fin.val (congrFun h ⟨i, hi⟩), by simp⟩
  rw [pr, Fintype.expect_bijective φ hb _ (fun a => if good 64 71 (ext a) then 1 else 0),
    Fintype.expect_eq_sum_div_card, ← count]
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_sum]
    exact congrArg₂ _ (sum_congr rfl fun a _ => by split_ifs <;> simp) (by norm_num)
  · intro y
    suffices h : win y = true ↔ good 64 71 (ext (φ y)) by
      by_cases g : good 64 71 (ext (φ y))
      · rw [if_pos g, if_pos (h.2 g)]
      · rw [if_neg g, if_neg fun k => g (h.1 k)]
    rw [good_congr (d' := digit y) fun i hi => by simp [ext, hi, φ]]
    simp only [win, decide_eq_true_eq, good, okAt, mem_range, ← sum_range_succ]
/-- The density of the windowed set lies between 2^-10.47 and 2^-10.46. -/
theorem density : (2 : ℝ) ^ (-10.47 : ℝ) ≤ pr (fun y => win y = true) ∧
    pr (fun y => win y = true) ≤ (2 : ℝ) ^ (-10.46 : ℝ) := by
  have a : (7255 * 2 ^ 118 : ℝ) ≤ 10000 * F 64 71 := by exact_mod_cast F_val.1
  have b : (10000 * F 64 71 : ℝ) ≤ 7257 * 2 ^ 118 := by exact_mod_cast F_val.2
  have c := rpow_rat (7255 / 10000 / 2 ^ 10) (by positivity) 1047 100 (by norm_num) (by decide +kernel)
  have d := rat_rpow (7257 / 10000 / 2 ^ 10) 1046 100 (by norm_num) (by decide +kernel)
  rw [dens_eq]
  generalize (F 64 71 : ℝ) = f at *
  constructor
  · refine le_trans (le_of_eq ?_) (c.trans ?_)
    · congr 1; norm_num
    · push_cast; linarith
  · refine le_trans ?_ (d.trans (le_of_eq ?_))
    · push_cast; linarith
    · congr 1; norm_num
/-- 2^24 independent tries all miss with chance at most 2^-17000. -/
theorem no_counter : (1 - pr (fun y => win y = true)) ^ (2 ^ 24 : ℕ) ≤ (2 : ℝ) ^ (-17000 : ℝ) := by
  have a : (7255 * 2 ^ 118 : ℝ) ≤ 10000 * F 64 71 := by exact_mod_cast F_val.1
  have b : (10000 * F 64 71 : ℝ) ≤ 7257 * 2 ^ 118 := by exact_mod_cast F_val.2
  rw [dens_eq]
  generalize (F 64 71 : ℝ) = f at *
  refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have := Real.log_two_lt_d9
  push_cast; linarith
end HashSigs.ConcreteParams
