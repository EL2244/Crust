import EKEX.DirectProduct.Height
import EKEX.Observers
import EKEX.Cost.Sizes
import Shared.Probability.Basic
import Shared.Complexity.Circuit.Numbers

/-! # A coin whose bias is a ratio of large numbers

The circuit draws a uniform number of 2000 bits and compares two polynomials in the bits of its input and of this number. -/

noncomputable section
namespace EKEX.RatioCoin
open Complexity Finset
open Nat (ofBits)
variable {α : Type} [Bits α] {f g : α → ℕ} {m m' d d' b b' n : ℕ}

theorem ofBits_eq_sum (x : Fin n → Bool) : ofBits x = ∑ k, if x k then 2 ^ k.val else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => cases first : x 0 <;> simp [Nat.ofBits_succ, ih, Fin.sum_univ_succ, mul_sum, pow_succ', first, add_comm]

/-- `f` is at most 2ᵇ, and is a weighted sum of `m` bits that take `d` gates each. -/
def Weighted (f : α → ℕ) (m d b : ℕ) : Prop :=
  (∀ x, f x ≤ 2 ^ b) ∧ ∃ (I : Type) (_ : Fintype I) (P : I → α → Bool) (w : I → ℕ),
    Fintype.card I = m ∧ (∀ i, HasCirc (P i) d) ∧ ∀ x, f x = ∑ i, if P i x then w i else 0

theorem Weighted.const {c : ℕ} (le : c ≤ 2 ^ b) : Weighted (fun _ : α => c) 1 0 b :=
  ⟨fun _ => le, Unit, inferInstance, fun _ _ => true, fun _ => c, rfl, fun _ => (IsProj.const _).hasCirc, by simp⟩

theorem Weighted.digits {x : α → Fin n → Bool} (h : IsProj x) : Weighted (fun a => ofBits (x a)) n 0 n :=
  ⟨fun _ => (Nat.ofBits_lt_two_pow _).le, Fin n, inferInstance, fun k a => x a k, fun k => 2 ^ k.val, by simp,
    fun k => ((IsProj.apply (δ := fun _ => Bool) k).comp h).hasCirc, fun _ => ofBits_eq_sum _⟩

theorem Weighted.add : Weighted f m d b → Weighted g m' d' b' → Weighted (fun x => f x + g x) (m + m') (d + d') (b + b' + 1)
  | ⟨le, I, _, P, w, size, h, eq⟩, ⟨le', I', _, P', w', size', h', eq'⟩ =>
    ⟨fun x => by
      have := (le x).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right b b'))
      have := (le' x).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left b' b))
      rw [pow_succ]; dsimp only; omega,
    I ⊕ I', inferInstance, Sum.elim P P', Sum.elim w w', by simp [size, size'],
      Sum.rec (fun i => (h i).mono (by omega)) (fun i => (h' i).mono (by omega)),
      fun x => by rw [Fintype.sum_sum_type]; exact congrArg₂ _ (eq x) (eq' x)⟩

theorem Weighted.mul : Weighted f m d b → Weighted g m' d' b' → Weighted (fun x => f x * g x) (m * m') (d + d' + 1) (b + b')
  | ⟨le, I, _, P, w, size, h, eq⟩, ⟨le', I', _, P', w', size', h', eq'⟩ =>
    ⟨fun x => pow_add 2 b b' ▸ Nat.mul_le_mul (le x) (le' x), I × I', inferInstance, fun i x => P i.1 x && P' i.2 x,
      fun i => w i.1 * w' i.2, by simp [size, size'], fun i => (h i.1).boolOp and (h' i.2), fun x => by
        simp only [eq, eq', sum_mul_sum, Fintype.sum_prod_type]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by cases P i x <;> simp⟩

theorem Weighted.hasCirc (h : Weighted f m d b) (B : ℕ) : HasCirc (fun x => bin B (f x)) (m * (d + 8 * B)) := by
  classical
  obtain ⟨-, I, _, P, w, rfl, h, eq⟩ := h
  simp only [eq]
  rw [← card_univ]
  induction (univ : Finset I) using Finset.induction_on with
  | empty => exact (IsProj.const (bin B 0)).hasCirc
  | insert i T new ih =>
    have term := HasCirc.ifThenElse (p := fun x => P i x = true) ((h i).congr (by simp))
      ((IsProj.const (bin B (w i))).hasCirc (s := 0)) ((IsProj.const (bin B 0)).hasCirc (s := 0))
    have low : IsProj fun (y : Fin (B + 1) → F2) (j : Fin B) => y j.castSucc := by fun_prop
    refine ((low.comp_circ ((hasCirc_num_add B).comp (term.prodMk ih))).congr fun x => ?_).mono
      (by rw [card_insert_of_notMem new, add_one_mul, len_fun, len_F2, Fintype.card_fin]; omega)
    show bin B _ = bin B (num (if P i x then bin B (w i) else bin B 0) + num (bin B _))
    rw [← apply_ite (bin B), num_bin_eq_mod, num_bin_eq_mod, sum_insert new, ← bin_mod, Nat.add_mod, bin_mod]

theorem Weighted.lt (hf : Weighted f m d b) (hg : Weighted g m' d' b') {s : ℕ}
    (cost : 4 * (b + b' + 1) + (m * (d + 8 * (b + b' + 1)) + m' * (d' + 8 * (b + b' + 1))) ≤ s) :
    HasCirc (fun x => decide (f x < g x)) s := by
  refine (((hasCirc_num_lt (b + b' + 1)).comp ((hf.hasCirc _).prodMk (hg.hasCirc _))).congr fun x => decide_eq_decide.mpr ?_).mono cost
  dsimp only
  rw [num_bin ((hf.1 x).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))),
    num_bin ((hg.1 x).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))]

theorem pr_ofBits_lt (n : ℕ) (y : ℝ) : max 0 (min (2 ^ n) y) ≤ 2 ^ n * ((unif (Fin n → Bool)).pr fun u => ofBits u < y) ∧
    2 ^ n * ((unif (Fin n → Bool)).pr fun u => ofBits u < y) ≤ max 0 (min (2 ^ n) (y + 1)) := by
  induction n generalizing y with
  | zero =>
    simp only [Nat.ofBits_zero, Nat.cast_zero, Law.pr_eq, Law.ex_const, pow_zero, max_def, min_def]
    constructor <;> split_ifs <;> linarith
  | succ n ih =>
    have split : ((unif (Fin (n + 1) → Bool)).pr fun u => ofBits u < y) =
        (((unif (Fin n → Bool)).pr fun u => ofBits u < y) + (unif (Fin n → Bool)).pr fun u => ofBits u < y - 2 ^ n) / 2 := by
      rw [unif_pi, Law.pi_finSnoc, ← unif_pi fun _ : Fin n => Bool]
      simp only [Law.pr_eq, Law.ex_bind, Law.ex_map, ex_unif_bool, ← Law.ex_add, ← Law.ex_div_const]
      simp [ofBits_eq_sum, Fin.sum_univ_castSucc, lt_sub_iff_add_lt]
    have pos : (0 : ℝ) < 2 ^ n := by positivity
    have halves (z : ℝ) : max 0 (min (2 ^ n * 2) z) = max 0 (min (2 ^ n) z) + max 0 (min (2 ^ n) (z - 2 ^ n)) := by
      generalize (2 : ℝ) ^ n = N at pos
      clear ih split
      grind
    rw [split, pow_succ, halves, halves, add_sub_right_comm]
    exact ⟨by linarith [(ih y).1, (ih (y - 2 ^ n)).1], by linarith [(ih y).2, (ih (y - 2 ^ n)).2]⟩

/-- Comparing a uniform number with a multiple of `q` gives a coin of bias nearly `q`. -/
theorem close_coin (n : ℕ) (q : ℝ) {test : (Fin n → Bool) → Bool} (h : ∀ u, test u ↔ ofBits u < 2 ^ n * q) :
    Close (1 / 2 ^ n) (law test) (coin q) := by
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨lower, upper⟩ := pr_ofBits_lt n (2 ^ n * q)
  have scale : 2 ^ n * max 0 (min 1 q) = max 0 (min (2 ^ n) (2 ^ n * q)) := by
    rw [mul_max_of_nonneg _ _ pos.le, mul_min_of_nonneg _ _ pos.le, mul_zero, mul_one]
  have more (N y : ℝ) : max 0 (min N (y + 1)) ≤ max 0 (min N y) + 1 := by clear lower upper scale h; grind
  rw [← Law.pr_congr _ h] at lower upper
  have near : |(unif (Fin n → Bool)).pr (test · = true) - max 0 (min 1 q)| ≤ 1 / 2 ^ n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_mul_le_mul_left (scale.trans_le lower) pos)), le_div_iff₀ pos]
    linarith [more (2 ^ n) (2 ^ n * q)]
  classical
  intro E
  rw [law, Law.map_eq_coin, coin_eq_clamp q, Law.pr_eq (coin _), Law.pr_eq (coin _), ex_coin (Law.pr_nonneg _ _) (Law.pr_le_one _ _),
    ex_coin (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))]
  obtain ⟨_, _⟩ := abs_le.mp near
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A coin of bias a |y - x| / (c + k (x + y)), for two numbers x and y of 256 bits. -/
theorem samples_ratio {a c k : ℕ} (ha : a ≤ 2 ^ 2000) (hc : c ≤ 2 ^ 2000) (hk : k ≤ 2 ^ 2000) (pos : 0 < c) :
    Samples (fun x : Bool → Fin 256 → Bool =>
      coin (a * |(ofBits (x true) : ℝ) - ofBits (x false)| / (c + k * (ofBits (x false) + ofBits (x true))))) (2 ^ 50) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2000 := ⟨_, rfl⟩
  rw [← hn] at ha hc hk
  have count (v : Bool) := Weighted.digits (x := fun y : (Bool → Fin 256 → Bool) × (Fin n → Bool) => y.1 v) (by fun_prop)
  have scaled (v : Bool) := ((Weighted.const (le_refl (2 ^ n))).mul (.const ha)).mul (count v)
  have compare (v : Bool) := (((Weighted.digits IsProj.id.snd).mul ((Weighted.const hc).add ((Weighted.const hk).mul
    ((count false).add (count true))))).add (scaled (!v))).lt (s := 2 ^ 45) (scaled v) (by rw [hn]; decide)
  refine ⟨n, by omega, _, ((compare true).boolOp or (compare false)).mono (by decide), fun x => ?_⟩
  rw [← hn]
  refine (close_coin n _ fun u => ?_).mono (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (by decide)) (by positivity))
  rw [mul_div_assoc', lt_div_iff₀ (by positivity), ← mul_assoc, abs_eq_max_neg, mul_max_of_nonneg _ _ (by positivity), lt_max_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [← Nat.cast_lt (α := ℝ), Bool.not_true, Bool.not_false]
  push_cast
  exact or_congr ⟨fun _ => by linarith, fun _ => by linarith⟩ ⟨fun _ => by linarith, fun _ => by linarith⟩

/-! ## The lean of two counts -/

attribute [local irreducible] ofBits

theorem samples_then {β γ δ : Type} [Bits β] [Bits γ] [Bits δ] {K : α → Law β} {s t u : ℕ} (h : Samples K s) {g : γ → α} (wires : IsProj g)
    {f : γ → β → δ} (after : HasCirc (fun y : γ × β => f y.1 y.2) t) (le : s + t ≤ u) : Samples (fun z => (K (g z)).map (f z)) u := by
  obtain ⟨r, few, draw, small, close⟩ := h
  refine ⟨r, by omega, fun y => f y.1 (draw (g y.1, y.2)), (after.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
    (small.comp_proj ((wires.comp IsProj.id.fst).prodMk IsProj.id.snd)))).mono (by omega), fun z => ?_⟩
  exact ((close (g z)).map (f z)).mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (pow_nonneg zero_le_two _))

/-- From two counts, a circuit can answer with a sign whose mean is their lean, times a given sign. -/
theorem exists_leaning {i e : ℕ} (hi : i ≤ 1500) (he : e ≤ 1500) :
    ∃ post : (Bool → Fin 256 → Bool) × Option Bool → Law (Option Bool), Samples post (2 ^ 70) ∧ ∀ x s,
      (post (x, s)).pr (· ≠ none) = |weight s| * |lean (ofBits (x false) * (2 ^ i / 2 ^ e)) (ofBits (x true) * (2 ^ i / 2 ^ e))| ∧
      (post (x, s)).ex weight = weight s * lean (ofBits (x false) * (2 ^ i / 2 ^ e)) (ofBits (x true) * (2 ^ i / 2 ^ e)) := by
  have small {c k m : ℕ} (hc : c ≤ 2 ^ 4) (hk : 4 + k ≤ m) : c * 2 ^ k ≤ 2 ^ m :=
    (Nat.mul_le_mul_right _ hc).trans (pow_add 2 4 k ▸ Nat.pow_le_pow_right two_pos hk)
  obtain ⟨ratio, hratio⟩ : ∃ ratio : (Bool → Fin 256 → Bool) → ℝ, ∀ x, ratio x = (10 * 2 ^ i : ℕ) *
    ((ofBits (x true) : ℝ) - ofBits (x false)) / ((14 * 2 ^ e : ℕ) + (7 * 2 ^ i : ℕ) * (ofBits (x false) + ofBits (x true))) :=
    ⟨_, fun _ => rfl⟩
  have biased : Samples (fun x => coin |ratio x|) (2 ^ 50) := by
    refine Eq.subst (motive := (Samples · (2 ^ 50))) (funext fun x => ?_)
      (samples_ratio (a := 10 * 2 ^ i) (c := 14 * 2 ^ e) (k := 7 * 2 ^ i) (small (by decide) (by omega)) (small (by decide) (by omega))
        (small (by decide) (by omega)) (by positivity))
    rw [hratio, abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (a := _ + _) (by positivity)]
  have count (v : Bool) := Weighted.digits (x := fun x : Bool → Fin 256 → Bool => x v) (by fun_prop)
  have negative : HasCirc (fun x => decide (ratio x < 0)) (2 ^ 30) :=
    ((count true).lt (count false) (by decide)).congr fun x => decide_eq_decide.mpr <| by
      rw [hratio, div_lt_iff₀ (by positivity), zero_mul, ← not_le, mul_nonneg_iff_of_pos_left (by positivity),
        not_le, sub_neg, Nat.cast_lt]
  have finish : HasCirc (fun y : (Bool × Option Bool) × Bool => if y.1.1 then y.1.2.map (xor y.2) else none) (2 ^ 20) :=
    (HasCirc.table _).mono (by simp [len_answer])
  refine ⟨_, samples_then biased (g := fun y : (Bool → Fin 256 → Bool) × Option Bool => y.1) (by fun_prop)
    (f := fun y b => if b then y.2.map (xor (decide (ratio y.1 < 0))) else none)
    (finish.comp (f := fun y : ((Bool → Fin 256 → Bool) × Option Bool) × Bool => ((y.2, y.1.2), decide (ratio y.1.1 < 0)))
      (.prodMk (IsProj.hasCirc (s := 0) (by fun_prop)) (negative.comp_proj IsProj.id.fst.fst))) (by decide), fun x s => ?_⟩
  have clamped : lean (ofBits (x false) * (2 ^ i / 2 ^ e)) (ofBits (x true) * (2 ^ i / 2 ^ e)) = max (-1) (min 1 (ratio x)) := by
    rw [lean, hratio]
    generalize ofBits (x false) = a, ofBits (x true) = b
    congr 2
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    field_simp
    ring
  dsimp only
  rw [clamped, coin_eq_clamp]
  generalize ratio x = r
  have size : max (-1) (min 1 r) = (if r < 0 then -1 else 1) * max 0 (min 1 |r|) := by clear * -; grind
  have h0 := le_max_left 0 (min 1 |r|)
  have h1 := max_le zero_le_one (min_le_left 1 |r|)
  rw [size]
  generalize max 0 (min 1 |r|) = q at h0 h1
  simp only [Law.pr_eq, Law.ex_map, ex_coin h0 h1]
  by_cases neg : r < 0 <;> rcases s with _ | _ | _ <;> simp [weight, neg, abs_of_nonneg h0]

end EKEX.RatioCoin
