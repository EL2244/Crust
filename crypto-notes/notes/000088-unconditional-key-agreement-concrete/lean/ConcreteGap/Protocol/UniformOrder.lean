import ConcreteGap.Protocol.Order
import ConcreteGap.Protocol.UniformBits
import Shared.Probability.Coupling

/-!
# Bob's order is nearly uniform

Every affine bijection has exactly one description by a shift and involutions, and Bob draws each part of the description
nearly uniformly.
-/

namespace ConcreteGap
open Complexity Finset

variable {a : ℕ} {k : Fin a}

instance : Inhabited {n : Point a // Outside k n} := ⟨Pi.single k 1, k, le_rfl, by simp⟩

theorem exchange_single (n : Point a) : exchange k n (Pi.single k 1) = n := by
  rw [exchange_apply, dotProduct_single, pivot, ite_eq_left (.inl rfl), mul_one, one_smul, add_left_comm, ZModModule.add_self,
    add_zero]

theorem exchange_of_low (n : Point a) {x : Point a} (low : ∀ i, k ≤ i → x i = 0) : exchange k n x = x := by
  have : pivot k n ⬝ᵥ x = 0 := sum_eq_zero fun i _ => by
    rw [pivot]
    split_ifs with h
    · rw [low i (h.elim Eq.ge fun h => h.1.le), mul_zero]
    · exact zero_mul _
  rw [exchange_apply, this, zero_smul, add_zero]

variable {n n' : ∀ k : Fin a, {n // Outside k n}} {l : List (Fin a)}

theorem exchanges_cons (x : Point a) : exchanges n (k :: l) x = exchange k (n k) (exchanges n l x) := rfl

theorem exchanges_of_low {x : Point a} (low : ∀ k ∈ l, ∀ i, k ≤ i → x i = 0) : exchanges n l x = x := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [exchanges_cons, ih fun k hk => low k (.tail _ hk), exchange_of_low _ (low k (.head _))]

theorem exchanges_congr (h : ∀ k ∈ l, n k = n' k) (x : Point a) : exchanges n l x = exchanges n' l x := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [exchanges_cons, exchanges_cons, ih fun k hk => h k (.tail _ hk), h k (.head _)]

/-- The first vector is the image of the first unit vector, and so on. -/
theorem eq_of_exchanges_eq (sorted : l.Pairwise (· < ·)) (h : ∀ x, exchanges n l x = exchanges n' l x) :
    ∀ k ∈ l, n k = n' k := by
  induction sorted with
  | nil => exact nofun
  | @cons k l later _ ih =>
    have first (n : ∀ k : Fin a, {n // Outside k n}) : exchanges n (k :: l) (Pi.single k 1) = n k := by
      rw [exchanges_cons, exchanges_of_low fun k' hk' i hi => by simp [((later k' hk').trans_le hi).ne'],
        exchange_single]
    have same : n k = n' k := Subtype.ext (by rw [← first n, ← first n', h])
    refine List.forall_mem_cons.2 ⟨same, ih fun x => (exchange_involutive (n k).2).injective ?_⟩
    simpa only [exchanges_cons, same] using h x

/-- A linear bijection that fixes the first unit vectors is a product of involutions for the other coordinates. -/
theorem exists_exchanges_eq (sorted : l.Pairwise (· < ·)) (upper : ∀ k ∈ l, ∀ i, k ≤ i → i ∈ l) {g : Point a → Point a}
    (add : ∀ x y, g (x + y) = g x + g y) (injective : g.Injective) (fixes : ∀ x, (∀ i ∈ l, x i = 0) → g x = x) :
    ∃ n, ∀ x, exchanges n l x = g x := by
  induction sorted generalizing g with
  | nil => exact ⟨default, fun x => (fixes x nofun).symm⟩
  | @cons k l later _ ih =>
    have mem (i) : i ∈ k :: l ↔ k ≤ i :=
      ⟨fun h => (List.mem_cons.1 h).elim Eq.ge fun h => (later i h).le, upper k (.head _) i⟩
    simp only [mem] at fixes
    have outside : Outside k (g (Pi.single k 1)) := by
      by_contra inside
      have := injective (fixes (g (Pi.single k 1)) fun i hi => F2.ne_one_iff.1 fun one => inside ⟨i, hi, one⟩)
      exact inside ⟨k, le_rfl, by simp [this]⟩
    have mem_tail (i) (hi : k < i) : i ∈ l := (List.mem_cons.1 ((mem i).2 hi.le)).resolve_left hi.ne'
    obtain ⟨n, hn⟩ := ih (g := fun x => exchange k (g (Pi.single k 1)) (g x))
      (fun k' hk' i hi => mem_tail i ((later k' hk').trans_le hi)) (fun x y => by rw [add, map_add])
      ((exchange_involutive outside).injective.comp injective) fun x zero => by
        have low (y : Point a) (hk : y k = 0) (hl : ∀ i, k < i → y i = 0) : exchange k (g (Pi.single k 1)) (g y) = y := by
          have (i) (hi : k ≤ i) : y i = 0 := hi.eq_or_lt.elim (· ▸ hk) (hl i)
          rw [fixes y this, exchange_of_low _ this]
        by_cases one : x k = 1
        · have := low (x + Pi.single k 1) (by simp [one]; rfl) fun i hi => by simp [zero i (mem_tail i hi), hi.ne']
          rw [add, map_add] at this
          have back := exchange_involutive outside (Pi.single k 1)
          rw [exchange_single] at back
          exact add_right_cancel (back ▸ this :)
        · exact low x (F2.ne_one_iff.1 one) fun i hi => zero i (mem_tail i hi)
    refine ⟨Function.update n k ⟨_, outside⟩, fun x => ?_⟩
    rw [exchanges_cons, Function.update_self, exchanges_congr fun i hi => Function.update_of_ne (later i hi).ne' _ n, hn]
    exact exchange_involutive outside _

namespace OrderData

theorem toEquiv_apply (o : OrderData a) (x : Point a) : o.toEquiv x = exchanges o.2 (List.finRange a) x + o.1 := rfl

theorem isAffineMap (o : OrderData a) : IsAffineMap o.toEquiv := fun x y z => by
  simp only [toEquiv_apply, map_add]
  linear_combination -ZModModule.add_self o.1

theorem ext {o o' : OrderData a} (h : ∀ x, o.toEquiv x = o'.toEquiv x) : o = o' := by
  have shift : o.1 = o'.1 := by
    simpa only [toEquiv_apply, exchanges_of_low (x := 0) fun _ _ _ _ => rfl, zero_add] using h 0
  refine Prod.ext shift (funext fun k => eq_of_exchanges_eq (List.pairwise_lt_finRange a) (fun x => ?_) k (by simp))
  simpa only [toEquiv_apply, shift, add_left_inj] using h x

theorem exists_eq {f : Point a → Point a} (affine : IsAffineMap f) (injective : f.Injective) :
    ∃ o : OrderData a, ∀ x, o.toEquiv x = f x := by
  obtain ⟨n, hn⟩ := exists_exchanges_eq (g := fun x => f x + f 0) (List.pairwise_lt_finRange a) (by simp)
    (fun x y => by linear_combination (norm := (simp only [add_zero]; ring)) affine x y 0)
    (fun x y h => injective (add_right_cancel h))
    fun x zero => by rw [show x = 0 from funext fun i => zero i (by simp), ZModModule.add_self]
  exact ⟨(f 0, n), fun x => by rw [toEquiv_apply, hn, add_assoc, ZModModule.add_self, add_zero]⟩

end OrderData

/-- Unless all tries give zero, each of the `2 ^ h - 1` other strings is drawn with the same probability. -/
theorem le_pr_firstNonzero {h : ℕ} {w : ℕ → F2} (nonzero : ∃ i < h, w i = 1) (tries : ℕ) {n : ℕ} (enough : h * tries ≤ n) :
    1 - (1 / 2 ^ h) ^ tries ≤
      (2 ^ h - 1) * (unif (Fin n → F2)).pr fun r => ∀ i < h, firstNonzero h tries (pad r) i = w i := by
  have large : (0 : ℝ) ≤ 2 ^ h - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
  induction tries generalizing n with
  | zero => simpa using mul_nonneg large (Law.pr_nonneg _ _)
  | succ tries ih =>
    rw [Nat.mul_succ] at enough
    have length : n = h + (n - h) := by omega
    obtain ⟨i, hi, one⟩ := nonzero
    have differ (r : Fin n → F2) (now : ∀ i < h, pad r i = w i) : ¬∀ i < h, pad r i = 0 := fun zero =>
      absurd ((zero i hi).symm.trans ((now i hi).trans one)) (by decide)
    -- Either the first string is `w`, or it is zero and a later one is.
    have cases : 1 / 2 ^ h * (unif (Fin (n - h) → F2)).pr (fun _ => True) +
        1 / 2 ^ h * (unif (Fin (n - h) → F2)).pr (fun r => ∀ i < h, firstNonzero h tries (pad r) i = w i) ≤
        (unif (Fin n → F2)).pr fun r => ∀ i < h, firstNonzero h (tries + 1) (pad r) i = w i := by
      rw [← pr_prefix_and length w fun _ => True,
        ← pr_prefix_and length (fun _ => 0) fun v => ∀ i < h, firstNonzero h tries v i = w i,
        ← Law.pr_or_of_disjoint _ fun r now later => differ r now.1 later.1]
      refine Law.pr_mono _ fun r => ?_
      rw [firstNonzero]
      rintro (⟨now, -⟩ | ⟨zero, later⟩)
      · rwa [ite_eq_right (differ r now)]
      · rwa [ite_eq_left zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cases large)
    have earlier := mul_le_mul_of_nonneg_left (ih (n := n - h) (by omega)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ h)
    have cancel : (1 / 2 ^ h : ℝ) * 2 ^ h = 1 := by field_simp
    rw [Law.pr_true, pow_succ]
    linarith

/-- The vector for one involution is within `2 ^ -W` of uniform. -/
theorem close_drawOutside (W : ℕ) (k : Fin a) :
    Close (1 / 2 ^ W) (law fun r : Fin (a + W) → F2 => drawOutside W k (pad r)) (unif _) := by
  classical
  have pos : 0 < a - k := Nat.sub_pos_of_lt k.2
  have count : (2 : ℝ) ^ k.1 * (2 ^ (a - k) - 1) ≤ Nat.card {n : Point a // Outside k n} := by
    have rare := (Law.pr_mono (unif (Point a)) (E := fun n => ¬Outside k n) fun n inside i hi => by
      rw [pad_of_lt _ (mem_Ico.1 hi).2]
      exact F2.ne_one_iff.1 fun one => inside ⟨_, (mem_Ico.1 hi).1, one⟩).trans
      (pr_pad_eq (S := Ico k.1 a) (fun i hi => (mem_Ico.1 hi).2) fun _ => 0).le
    have all : (Nat.card (Point a) : ℝ) = 2 ^ k.1 * 2 ^ (a - k) := by simp [← pow_add]
    rw [Law.pr_not, pr_unif', Nat.card_Ico, all, sub_le_comm, le_div_iff₀ (by positivity)] at rare
    exact le_of_eq_of_le (by field_simp) rare
  have tries := Nat.lt_mul_div_succ W pos
  have error : (1 / 2 ^ (a - k) : ℝ) ^ (W / (a - k) + 1) ≤ 1 / 2 ^ W := by
    rw [div_pow, one_pow, ← pow_mul]; gcongr; norm_num
  refine (close_of_mass_ratio (ε := 1 / 2 ^ W) (bad := fun _ => False) (by positivity) ?_).mono (by simp)
  rintro ⟨n, i, hi, one⟩ - -
  have likely := le_pr_firstNonzero (h := a - k) (w := skip k (pad n))
    ⟨i - k, by omega, by rwa [skip, Nat.add_sub_cancel' hi, pad_val]⟩ (W / (a - k) + 1) (n := a - k + W)
    (by have := Nat.mul_div_le W (a - k); rw [Nat.mul_succ]; omega)
  refine le_trans ?_ ((pr_prefix_and (n := a + W) (k := k) (m := a - k + W) (by omega) (pad n)
    fun v => ∀ i < a - k, firstNonzero (a - k) (W / (a - k) + 1) v i = skip k (pad n) i).ge.trans
      (Law.pr_mono _ fun r ⟨low, high⟩ => Subtype.ext (funext fun i => ?_)))
  · rw [mass_unif', mul_one_div, div_le_iff₀ (by exact_mod_cast Nat.card_pos)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left count (mul_nonneg (by positivity) (Law.pr_nonneg _ _)))
    exact ((sub_le_sub_left error 1).trans likely).trans_eq (by field_simp)
  · simp only [drawOutside]
    split_ifs with h
    · rw [low i h, pad_val]
    · rw [high _ (by omega), skip, Nat.add_sub_cancel' (not_lt.1 h), pad_val]

/-- Bob's order is within `a 2^-W` of uniform. -/
theorem close_drawOrder (a W : ℕ) : Close (a / 2 ^ W) (law (drawOrder (a := a) (W := W))) (unif _) := by
  have parts := (Close.refl (unif (Point a))).prod (Close.pi (close_drawOutside (a := a) W))
  rw [← unif_pi, unif_prod_unif, ← law_pi_eq_pi, ← law_id (Ω := Point a), ← law_pair] at parts
  exact parts.mono (by simp [div_eq_mul_inv])

end ConcreteGap
