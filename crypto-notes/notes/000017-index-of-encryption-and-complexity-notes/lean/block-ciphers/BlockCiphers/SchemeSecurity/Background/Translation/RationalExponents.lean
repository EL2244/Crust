import Mathlib
import BlockCiphers.Definitions.PseudorandomFunctions
import BlockCiphers.SchemeSecurity.HintProblem.QuasipolynomialHintHardness
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import Foundations.Machines

/-! The definitions have fractions as exponents, and the proofs have real numbers. This file translates the hypotheses
and the conclusion. -/

open scoped Classical

namespace ThreeXors.Bridge
open ThreeXors

/-! Exponents. -/
theorem le_rpow_iff (k : Nat) {x : ℝ} (hx : 0 ≤ x) (a : Nat) {b : Nat} (hb : 0 < b) :
    (k : ℝ) ≤ x ^ ((a : ℝ) / b) ↔ (k : ℝ) ^ b ≤ x ^ a := by
  have h : (x ^ ((a : ℝ) / b)) ^ b = x ^ a := by
    rw [← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hb.ne'), Real.rpow_natCast]
  rw [← h, pow_le_pow_iff_left₀ (Nat.cast_nonneg k) (Real.rpow_nonneg hx _) hb.ne']

theorem floor_pow (n a : Nat) {b : Nat} (hb : 0 < b) : ⌊(n : ℝ) ^ ((a : ℝ) / b)⌋₊ ^ b ≤ n ^ a := by
  have := (le_rpow_iff _ (Nat.cast_nonneg n) a hb).1 (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) ((a : ℝ) / b)))
  exact_mod_cast this

theorem le_ceil_level {t k a b : Nat} (hb : 0 < b) (ht : 1 ≤ t) (h : k ^ b ≤ t.log2 ^ a) :
    k ≤ ⌈Real.logb 2 t ^ ((a : ℝ) / b)⌉₊ := by
  have h1 : (k : ℝ) ≤ (t.log2 : ℝ) ^ ((a : ℝ) / b) := (le_rpow_iff k (Nat.cast_nonneg _) a hb).2 (by exact_mod_cast h)
  have h2 : (t.log2 : ℝ) ≤ Real.logb 2 t := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.2 ht), Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by omega : t ≠ 0)
  have h3 := Real.rpow_le_rpow (Nat.cast_nonneg _) h2 (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b))
  exact_mod_cast (h1.trans h3).trans (Nat.le_ceil _)

/-! Machines. -/
theorem encryption {a b : Nat} (hb : 0 < b) (h : Notions.EncryptionAtLevel Notions.PolyTime ((a : ℝ) / b)) :
    Encryption a b := by
  obtain ⟨E, ⟨k, e, d⟩, h⟩ := h
  obtain ⟨N, h⟩ := Filter.eventually_atTop.1 h
  refine ⟨scheme E, N + 1, polyTime k, polyTime e, polyTime d, fun t ht j hj => ?_⟩
  exact cca_mono (cca E t _ (h t (by omega))) (Nat.pow_pos (by decide))
    (Nat.pow_le_pow_right (by decide) (le_ceil_level hb (by omega) hj))

/-! Formulas. -/
def bin {ι : Type} {d : Nat} (θ : Fin 4) (l r : Notions.Threshold ι 2 d) : Notions.Threshold ι 2 (d + 1) :=
  .gate θ fun j => if j = 0 then l else r

theorem card_two (u : Fin 2 → Fin 2) :
    (Finset.univ.filter fun j : Fin 2 => @Eq (ZMod 2) (u j) 1).card = (u 0).val + (u 1).val := by
  rw [Finset.card_filter, Fin.sum_univ_two]
  have : ∀ v : Fin 2, (if @Eq (ZMod 2) v 1 then 1 else 0) = v.val := fun v => by
    match v with
    | 0 => exact ite_eq_right (by decide : ¬ @Eq (Fin 2) 0 1)
    | 1 => exact ite_eq_left rfl
  exact congrArg₂ (· + ·) (by convert this (u 0)) (by convert this (u 1))

theorem gate_val {ι : Type} {d : Nat} (θ : Fin 4) (g : Fin 2 → Notions.Threshold ι 2 d) (x : Bits ι) :
    @Eq (Fin 2) ((Notions.Threshold.gate θ g).val x)
      (if θ.val ≤ Fin.val (n := 2) ((g 0).val x) + Fin.val (n := 2) ((g 1).val x) then 1 else 0) := by
  rw [← card_two fun j => (g j).val x]
  exact if_congr (by congr!) rfl rfl

theorem full {ι : Type} (φ : Formula ι) : ∀ d, φ.depth ≤ d → ∀ u : Fin 2 → Fin 2,
    ∃ T : Notions.Threshold ι 2 (2 * d), ∀ x : Bits ι, @Eq (Fin 2) (T.val x) (u (φ.val x)) := by
  have up {k : Nat} {f : Bits ι → Fin 2} (h : ∃ T : Notions.Threshold ι 2 0, ∀ x : Bits ι, @Eq (Fin 2) (T.val x) (f x)) :
      ∃ T : Notions.Threshold ι 2 k, ∀ x : Bits ι, @Eq (Fin 2) (T.val x) (f x) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨T, h⟩ := ih
      refine ⟨.gate (1 : Fin 4) fun _ => T, fun x => (gate_val _ _ x).trans ?_⟩
      rw [h]; generalize f x = v; revert v; decide
  induction φ with
  | var i =>
    intro d _ u
    refine up ⟨.leaf (if u 0 = u 1 then none else some i) (u 0), fun x => ?_⟩
    have : ∀ a b v : Fin 2, (if a = b then 0 else v) + a = if v = 0 then a else b := by decide
    have hv : ∀ v : Fin 2, u v = if v = 0 then u 0 else u 1 := fun v => by match v with | 0 => rfl | 1 => rfl
    show _ = u (x i)
    rw [hv (x i), ← this]
    by_cases e : u 0 = u 1
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e]; rfl
  | const c => intro d _ u; exact up ⟨.leaf none (u c), fun x => zero_add (u c : ZMod 2)⟩
  | gate f a b iha ihb =>
    intro d hd u
    obtain _ | d := d
    · exact absurd hd (by simp [Formula.depth])
    have ha : a.depth ≤ d := by simp only [Formula.depth] at hd; omega
    have hb : b.depth ≤ d := by simp only [Formula.depth] at hd; omega
    obtain ⟨a0, h0⟩ := iha d ha (· + 1); obtain ⟨a1, h1⟩ := iha d ha id
    obtain ⟨b0, k0⟩ := ihb d hb fun v => u (f 0 v); obtain ⟨b1, k1⟩ := ihb d hb fun v => u (f 1 v)
    refine ⟨bin 1 (bin 2 a0 b0) (bin 2 a1 b1), fun x => ?_⟩
    have v {d : Nat} (θ : Fin 4) (l r : Notions.Threshold ι 2 d) : @Eq (Fin 2) ((bin θ l r).val x)
      (if θ.val ≤ Fin.val (n := 2) (l.val x) + Fin.val (n := 2) (r.val x) then 1 else 0) := gate_val θ _ x
    refine (v _ _ _).trans ?_
    rw [v, v, h0, h1, k0, k1]
    show _ = u (f (a.val x) (b.val x))
    generalize b.val x = w
    have : ∀ v : Fin 2, u (f v w) = if v = 0 then u (f 0 w) else u (f 1 w) := fun v => by match v with | 0 => rfl | 1 => rfl
    rw [this (a.val x)]
    generalize a.val x = v; generalize u (f 0 w) = p; generalize u (f 1 w) = q
    revert v p q; decide

theorem size_le (c n : Nat) : (2 + 2) ^ (2 * (c * n.log2 + c)) ≤ Crypto.poly (16 ^ c + 8 * c) n := by
  unfold Crypto.poly
  have e : (2 + 2) ^ (2 * (c * n.log2 + c)) = (2 ^ n.log2) ^ (4 * c) * 16 ^ c := by
    rw [show 2 + 2 = 2 ^ 2 from rfl, show 16 = 2 ^ 4 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; rw [Nat.mul_comm n.log2, Nat.mul_assoc]; omega
  rw [e]
  by_cases h : n ≤ 1
  · have : n.log2 = 0 := by obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
                            all_goals rfl
    rw [this]; simp only [Nat.pow_zero, Nat.one_pow, Nat.one_mul]; omega
  · have h1 : (2 ^ n.log2) ^ (4 * c) ≤ n ^ (4 * c) := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
    have h2 : 16 ^ c ≤ n ^ (4 * c) := by
      rw [show 16 = 2 ^ 4 from rfl, ← Nat.pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    have h3 := Nat.mul_le_mul h1 h2
    rw [← Nat.pow_add] at h3
    exact Nat.le_trans h3 (Nat.le_trans (Nat.pow_le_pow_right (by omega)
      (Nat.le_trans (by omega : 4 * c + 4 * c ≤ 8 * c) (Nat.le_add_left _ _))) (Nat.le_add_right _ _))

theorem inNC1 {F : Family} (h : InNC1 F) : Notions.InNC1 F := by
  obtain ⟨c, h⟩ := h
  have : ∀ n, ∃ T : Notions.Threshold (Fin (n + n)) 2 (2 * (c * n.log2 + c)), ∀ z, F n z = T.val z := fun n =>
    let ⟨φ, hd, e⟩ := h n
    let ⟨T, g⟩ := full φ _ hd id
    ⟨T, fun z => (e z).trans (g z).symm⟩
  exact ⟨fun _ => 2, fun n => 2 * (c * n.log2 + c), fun n => (this n).choose, ⟨_, size_le c⟩, fun n => (this n).choose_spec⟩

/-! Tables. -/
theorem at_place {n : Nat} (x : Bits (Fin n)) : (bits n)[place x] = x := List.getElem_idxOf _

theorem place_at {n : Nat} (j : Fin (bits n).length) : place (bits n)[j] = j :=
  Fin.ext ((full_bits n).1.idxOf_getElem j j.2)

theorem table {F : Family} {n S : Nat}
    (h : Indistinguishable (bits n) (fun key (j : Fin (bits n).length) => F n (append key (bits n)[j])) (bits (bits n).length) id S) :
    Notions.Indistinguishable (fun k : Notions.Bits (Fin n) => fun x : Notions.Bits (Fin n) => F n (Fin.append k x)) id S := by
  intro A hA
  have := h _ (hasCircuit_subst (fun x => .inl (place x)) hA)
  rw [close_iff] at this
  refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) this
  · refine (prob_eq (full_bits n) _).trans (congrArg _ ?_)
    funext key
    refine propext ((unit_iff _).trans (iff_of_eq (congrArg (fun z => @Eq (Fin 2) (A z ()) 1) (funext fun x => ?_))))
    show F n _ = F n (append key (bits n)[place x])
    exact congrArg (F n) ((append_eq key x).symm.trans (congrArg (append key) (at_place x).symm))
  · refine (prob_eq (full_map (full_bits (bits n).length) (fun T (x : Bits (Fin n)) => T (place x)) (fun T j => T (bits n)[j])
      (fun T => funext fun j => congrArg T (place_at j)) fun T => funext fun x => congrArg T (at_place x)) _).trans
      ((prob_map _ _ _).trans (congrArg _ ?_))
    funext T
    exact propext (unit_iff _)

theorem secure {F : Family} {a b : Nat} (hb : 0 < b) (h : Secure F a b) : Notions.Family.Secure F ((a : ℝ) / b) :=
  let ⟨N, h⟩ := h
  Filter.eventually_atTop.2 ⟨N, fun n hn => table (h n hn _ (floor_pow n a hb))⟩

theorem subexp {F : Family} {q : Nat} (h : Secure F 1 q) : Notions.SubexponentiallySecure F :=
  let ⟨N, h⟩ := h
  ⟨q, Filter.eventually_atTop.2 ⟨N, fun n hn m hm => table (h n hn m (by rwa [Nat.pow_one]))⟩⟩

/-! Parity-SAT. -/
def tree {v : Nat} : {d : Nat} → Tree v d → Notions.Threshold (Fin v) 2 d
  | _, .leaf i c => .leaf i c
  | _, .gate θ l r => bin θ (tree l) (tree r)

theorem tree_val {v d : Nat} (φ : Tree v d) (x : Bits (Fin v)) : @Eq (Fin 2) ((tree φ).val x) (φ.val x) := by
  induction φ with
  | leaf i c => rfl
  | gate θ l r hl hr => exact (gate_val θ _ x).trans (by rw [Tree.val, ← hl, ← hr]; rfl)

theorem tree_code {v d : Nat} (φ : Tree v d) : @Eq (List (Fin 2)) (tree φ).code φ.code := by
  induction φ with
  | leaf i c => exact congrArg (List.cons c) (congrArg List.ofFn (funext fun j => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim _ _)))
  | gate θ l r hl hr =>
    rw [Tree.code, ← hl, ← hr]
    refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun j => congrArg (fun d => @ite _ _ d _ _) (Subsingleton.elim _ _))) ?_
    exact congrArg ((tree l).code ++ ·) (List.append_nil (tree r).code)

theorem parity {α : Type} (f : α → Fin 2) (l : List α) :
    Fin.val (n := 2) (@List.map α (ZMod 2) f l).sum = (l.filter fun x => f x = 1).length % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    refine (Fin.val_add (n := 2) (f a) (@List.map α (ZMod 2) f l).sum).trans ?_
    rw [ih, List.filter_cons]
    match h : f a with
    | 0 => simp
    | 1 => simp; omega

theorem paritySat {a b : Nat} (hb : 0 < b) (h : ParitySatHard a b) : Notions.ParitySatHard ((a : ℝ) / b) := by
  obtain ⟨d, N, h⟩ := h
  refine ⟨d, Filter.eventually_atTop.2 ⟨N, fun v hv ⟨L, A, hA, g⟩ => h v hv _ (floor_pow v a hb) ⟨L, A, hasCircuit hA, fun φ => ?_⟩⟩⟩
  have := g (tree φ)
  rw [tree_code] at this
  refine (congrArg (Fin.val (n := 2)) this).trans ?_
  refine Eq.trans (congrArg (Fin.val (n := 2)) ?_) (parity (fun x => φ.val x) (bits v))
  refine Eq.trans ?_ (List.sum_toFinset (fun x : Bits (Fin v) => (φ.val x : ZMod 2)) (full_bits v).1)
  refine Finset.sum_congr ?_ fun x _ => tree_val φ x
  exact Finset.ext fun x => ⟨fun _ => List.mem_toFinset.2 ((full_bits v).2 x), fun _ => Finset.mem_univ x⟩

/-! The Hint property. -/
theorem hintsHard {a b : Nat} (hb : 0 < b) (h : HintsHard a b) : Pke.IndependentFactors.HintsHard ((a : ℝ) / b) :=
  let ⟨N, h⟩ := h
  Filter.eventually_atTop.2 ⟨N, fun n hn g => h n hn _ (floor_pow _ a hb) (hintSolved g)⟩

theorem frac_lt {a b a' b' : Nat} (hb : 0 < b) (hb' : 0 < b') (h : a' * b < a * b') : (a' : ℝ) / b' < (a : ℝ) / b :=
  (div_lt_div_iff₀ (Nat.cast_pos.2 hb') (Nat.cast_pos.2 hb)).2 (by exact_mod_cast h)

theorem half_lt {a b : Nat} (hb : 0 < b) (h : b < 2 * a) : (1 : ℝ) / 2 < (a : ℝ) / b := by
  have := frac_lt (a' := 1) (b' := 2) hb (by decide) (by omega : 1 * b < a * 2)
  exact_mod_cast this

theorem lt_two {a b a' b' : Nat} (hb : 0 < b) (hb' : 0 < b') (h : a' * b < 2 * a * b') : (a' : ℝ) / b' < 2 * ((a : ℝ) / b) := by
  have := frac_lt hb hb' h
  rwa [Nat.cast_mul, mul_div_assoc] at this

end ThreeXors.Bridge
