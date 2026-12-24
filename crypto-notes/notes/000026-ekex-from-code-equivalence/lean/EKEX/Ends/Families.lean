import EKEX.Geometry.DualContainment

/-! # How many eligible parity checks a random code has

Eligible vectors lie in the dual code independently in pairs, apart from their signs, so their number is close to its mean. If a
combination of two of them is rarely eligible, then any twenty or so that lie in the dual are linearly independent. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {I α β : Type} [Fintype I] {h j s ℓ : ℕ} {𝓔 C S : Finset (I → ZMod p)} {μ : Law (ZMod p)} {ω ζ N : ℝ}
  {X : Code p I} {z : I → ZMod p}

/-- The union bound. -/
theorem pr_exists_le_num [Finite α] (ν : Law β) {P : α → Prop} {E : α → β → Prop} {n x : ℝ} (few : num P ≤ n) (x0 : 0 ≤ x)
    (each : ∀ a, P a → ν.pr (E a) ≤ x) : (ν.pr fun b => ∃ a, P a ∧ E a b) ≤ n * x := by
  have := Fintype.ofFinite α
  refine le_trans ?_ (mul_le_mul_of_nonneg_right few x0)
  simpa [num_eq_sum] using ν.pr_exists_mem_le_card_mul (univ.filter P) (E := E) fun a m => each a (mem_filter.1 m).2

theorem num_le_card [Finite α] {P : α → Prop} {T : Finset α} (sub : ∀ a, P a → a ∈ T) : num P ≤ #T := by
  have := Fintype.ofFinite α
  exact (num_mono sub).trans (by simp [num_eq_sum])

theorem num_mul_le_pr [Finite α] (ν : Law α) {P E : α → Prop} (sub : ∀ a, P a → ω ≤ ν.mass a ∧ E a) : num P * ω ≤ ν.pr E := by
  have := Fintype.ofFinite α
  rw [num_mul, ← sum_filter]
  exact (sum_le_sum fun a m => (sub a (mem_filter.1 m).2).1).trans ((ν.pr_eq_sum P).ge.trans (ν.pr_mono fun a k => (sub a k).2))

/-- The eligible vectors come in opposite pairs. Independent entries from `μ` give each of them with probability at least `ω`. -/
structure Family (𝓔 : Finset (I → ZMod p)) (μ : Law (ZMod p)) (ω : ℝ) : Prop where
  neg_mem : ∀ z ∈ 𝓔, -z ∈ 𝓔
  rigid : ∀ z ∈ 𝓔, ∀ c : ZMod p, c • z ∈ 𝓔 → c = 1 ∨ c = -1
  pos : 0 < ω
  likely : ∀ z ∈ 𝓔, ω ≤ ∏ i, μ.mass (z i)

theorem Family.ne_zero (F : Family 𝓔 μ ω) (m : z ∈ 𝓔) : z ≠ 0 := fun e => by simpa using F.rigid z m 0 (by rwa [zero_smul, ← e])

/-- The eligible parity checks of `X`. -/
def checks (𝓔 : Finset (I → ZMod p)) (X : Code p I) : Finset (I → ZMod p) := 𝓔.filter (· ∈ X.dual)

theorem mem_checks : z ∈ checks 𝓔 X ↔ z ∈ 𝓔 ∧ z ∈ X.dual := mem_filter

theorem pr_le_dual {W : Code p I} (d : W.dim = j) (long : 2 * (j + h) + 130 ≤ Fintype.card I) (small : j ≤ 2 ^ 20) :
    (1 - negligible) / ((p : ℝ) ^ h) ^ j ≤ ((randomCode p I h).pr fun X => W ≤ X.dual) ∧
      ((randomCode p I h).pr fun X => W ≤ X.dual) ≤ (1 + negligible) / ((p : ℝ) ^ h) ^ j := by
  subst d
  have q := p_pos (p := p); have := abs_le.1 (abs_pr_le_dual W long small)
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), ← pow_mul]; constructor <;> linarith

theorem pr_mem_dual (n : z ≠ 0) (long : 2 * h + 132 ≤ Fintype.card I) :
    (1 - negligible) / p ^ h ≤ ((randomCode p I h).pr fun X => z ∈ X.dual) ∧
      ((randomCode p I h).pr fun X => z ∈ X.dual) ≤ (1 + negligible) / p ^ h := by
  simpa only [line_le, pow_one] using pr_le_dual (h := h) (dim_line n) (by omega) (by omega)

/-- **The number of eligible checks** has mean `m` and variance `2 m`. -/
theorem Family.ex_sub_sq_le (F : Family 𝓔 μ ω) (long : 2 * h + 134 ≤ Fintype.card I) {m : ℝ} (mean : #𝓔 / (p : ℝ) ^ h = m) (few : m ≤ 1000) :
    ((randomCode p I h).ex fun X => ((#(checks 𝓔 X) : ℝ) - m) ^ 2) ≤ 2 * m + 1 := by
  have q := p_pos (p := p); have n0 := negligible_pos
  have first : (1 - negligible) * m ≤ (randomCode p I h).ex fun X => #(checks 𝓔 X) := by
    unfold checks; rw [Law.ex_card_filter _ 𝓔 fun z (X : Code p I) => z ∈ X.dual]
    exact le_of_eq_of_le (by rw [sum_const, nsmul_eq_mul, ← mean]; ring) (sum_le_sum fun z k => (pr_mem_dual (F.ne_zero k) (by omega)).1)
  have both (z) (k : z ∈ 𝓔) : ∑ y ∈ 𝓔, ((randomCode p I h).pr fun X => z ∈ X.dual ∧ y ∈ X.dual) ≤ (1 + negligible) / p ^ h * (2 + m) := by
    refine (sum_le_sum (g := fun y => (1 + negligible) / p ^ h * ((if y ∈ ({z, -z} : Finset _) then 1 else 0) + 1 / p ^ h))
      fun y l => ?_).trans ?_
    · split
      · exact ((Law.pr_mono _ fun _ t => t.1).trans (pr_mem_dual (F.ne_zero k) (by omega)).2).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      next n =>
      have := (pr_le_dual (h := h) (W := line z ⊔ line y) (j := 2) (by
        rw [dim_sup_line fun t => n ?_, dim_line (F.ne_zero k)]
        obtain ⟨c, rfl⟩ := mem_line.1 t
        rcases F.rigid z k c l with e | e <;> simp [e]) (by omega) (by omega)).2
      simp only [sup_le_iff, line_le] at this
      exact this.trans_eq (by ring)
    · rw [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one_div, mean]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
      exact_mod_cast (card_le_card fun _ t => (mem_filter.1 t).2).trans card_le_two
  have second : ((randomCode p I h).ex fun X => (#(checks 𝓔 X) : ℝ) ^ 2) ≤ (1 + negligible) * (m * (2 + m)) := by
    refine le_of_eq_of_le ?_ ((sum_le_sum both).trans_eq (by rw [sum_const, nsmul_eq_mul, ← mean]; ring))
    simp only [Law.pr_eq, ← Law.ex_sum]
    exact Law.ex_congr _ fun X => by rw [checks, ← sum_boole, sq, sum_mul_sum]; simp only [ite_and, ite_mul, one_mul, zero_mul]
  have m0 : 0 ≤ m := by rw [← mean]; positivity
  have small : negligible ≤ 1 / 2 ^ 30 := by unfold negligible; norm_num
  simp only [sub_sq, Law.ex_add, Law.ex_sub, Law.ex_mul_const, Law.ex_const_mul, Law.ex_const]
  linarith [mul_le_mul_of_nonneg_left first m0, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 few 2) n0.le, mul_le_mul_of_nonneg_left few n0.le]

/-- At most `N` pairs of eligible vectors have a given combination that is eligible again. -/
def SumFree (𝓔 : Finset (I → ZMod p)) (N : ℝ) : Prop := ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → ∀ w,
  (num fun x : (I → ZMod p) × (I → ZMod p) => x.1 ∈ 𝓔 ∧ x.2 ∈ 𝓔 ∧ a • x.1 + b • x.2 + w ∈ 𝓔) ≤ N

/-- An eligible vector has `ℓ` entries in `A`, and a combination has each entry there with probability only `ζ`. -/
theorem Family.sumFree (F : Family 𝓔 μ ω) {A : ZMod p → Prop} [DecidablePred A] (many : ∀ z ∈ 𝓔, #{i | A (z i)} = ℓ)
    (rare : ∀ a b w : ZMod p, a ≠ 0 → b ≠ 0 → ((μ.prod μ).pr fun x => A (a * x.1 + b * x.2 + w)) ≤ ζ) :
    SumFree 𝓔 ((1 + ζ) ^ Fintype.card I / 2 ^ ℓ / ω ^ 2) := fun a b a0 b0 w => by
  refine le_trans (num_le_of_inj (R := fun x : I → ZMod p × ZMod p => (fun i => (x i).1) ∈ 𝓔 ∧ (fun i => (x i).2) ∈ 𝓔 ∧
    (fun i => a * (x i).1 + b * (x i).2 + w i) ∈ 𝓔) (fun x i => (x.1 i, x.2 i)) (fun _ k => k)
    fun x y _ _ e => Prod.ext (funext fun i => congrArg (fun f => (f i).1) e) (funext fun i => congrArg (fun f => (f i).2) e)) ?_
  rw [le_div_iff₀ (pow_pos F.pos 2)]
  refine (num_mul_le_pr ((μ.prod μ).iid I) fun x k => ⟨?_, ?_⟩).trans ((Law.pr_ge_le _ (c := 2 ^ ℓ)
    (φ := fun x : I → ZMod p × ZMod p => ∏ i, if A (a * (x i).1 + b * (x i).2 + w i) then 2 else 1)
    (fun _ => prod_nonneg fun _ _ => by split <;> norm_num) (by positivity)).trans (div_le_div_of_nonneg_right ?_ (by positivity)))
  · simp only [Law.mass_pi, Law.mass_prod, prod_mul_distrib, sq]
    exact mul_le_mul (F.likely _ k.1) (F.likely _ k.2.1) F.pos.le (F.pos.le.trans (F.likely _ k.1))
  · rw [← prod_filter, prod_const, many _ k.2.2]
  · rw [Law.ex_pi_prod _ fun i (x : ZMod p × ZMod p) => if A (a * x.1 + b * x.2 + w i) then 2 else 1, ← card_univ, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => by split <;> norm_num) fun i _ => ?_
    rw [Law.ex_ite]; linarith [rare a b (w i) a0 b0]

def spanOf (S : Finset (I → ZMod p)) : Code p I := .span (ZMod p) S

theorem spanOf_insert (z : I → ZMod p) (S : Finset (I → ZMod p)) : spanOf (insert z S) = spanOf S ⊔ line z := by
  rw [spanOf, coe_insert, Submodule.span_insert, sup_comm]; rfl

theorem dim_spanOf_le (S : Finset (I → ZMod p)) : (spanOf S).dim ≤ #S := finrank_span_finset_le_card S

theorem independent_erase (free : (spanOf S).dim = #S) (m : z ∈ S) : (spanOf (S.erase z)).dim = #(S.erase z) ∧ z ∉ spanOf (S.erase z) := by
  have := dim_spanOf_le (S.erase z); have := dim_sup_line_le (spanOf (S.erase z)) z
  rw [← card_erase_add_one m, ← congrArg spanOf (insert_erase m), spanOf_insert] at free
  exact ⟨by omega, fun k => by rw [sup_eq_left.2 (line_le.2 k)] at free; omega⟩

/-- Some `j + 2` independent eligible checks have an eligible combination in which the last two take part. -/
def Related (𝓔 : Finset (I → ZMod p)) (j : ℕ) (X : Code p I) : Prop :=
  ∃ S, (S ∈ powersetCard j 𝓔 ∧ (spanOf S).dim = j) ∧ ∃ w, w ∈ spanOf S ∧ ∃ c : ZMod p × ZMod p, (c.1 ≠ 0 ∧ c.2 ≠ 0) ∧
    ∃ x : (I → ZMod p) × (I → ZMod p), ((x.1 ∈ 𝓔 ∧ x.2 ∈ 𝓔 ∧ c.1 • x.1 + c.2 • x.2 + w ∈ 𝓔) ∧ x.2 ∉ spanOf S ∧ x.1 ∉ spanOf S ⊔ line x.2) ∧
      spanOf S ⊔ line x.2 ⊔ line x.1 ≤ X.dual

theorem SumFree.pr_related (F : SumFree 𝓔 N) (long : 2 * (j + h) + 134 ≤ Fintype.card I) (small : j ≤ 1000) :
    (randomCode p I h).pr (Related 𝓔 j) ≤ ((#𝓔 : ℝ) / (p : ℝ) ^ h * p) ^ j * (2 * p ^ 2 * N / ((p : ℝ) ^ h) ^ 2) := by
  have q := p_pos (p := p)
  have N0 := (num_nonneg _).trans (F 1 1 one_ne_zero one_ne_zero 0)
  refine le_of_le_of_eq (b := (#𝓔 : ℝ) ^ j * ((p : ℝ) ^ j * ((p : ℝ) ^ 2 * (N * (2 / ((p : ℝ) ^ h) ^ (j + 2)))))) ?_
    (by rw [mul_pow, div_pow, pow_add]; field_simp)
  refine pr_exists_le_num _ ((num_le_card fun _ k => k.1).trans (by rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow _ _))
    (by positivity) fun S free => ?_
  refine pr_exists_le_num _ (by rw [num_mem, free.2]) (by positivity) fun w _ => ?_
  refine pr_exists_le_num _ ((num_le_card fun c _ => mem_univ c).trans (by simp [sq])) (by positivity) fun c ne => ?_
  refine pr_exists_le_num _ ((num_mono fun _ k => k.1).trans (F c.1 c.2 ne.1 ne.2 w)) (by positivity) fun x k => ?_
  exact (pr_le_dual (j := j + 2) (by rw [dim_sup_line k.2.2, dim_sup_line k.2.1, free.2]) (by omega) (by omega)).2.trans
    (div_le_div_of_nonneg_right (by unfold negligible; norm_num) (by positivity))

/-- Without such relations, any `2 s - 1` eligible checks include `s` independent ones. -/
theorem Family.exists_independent (F : Family 𝓔 μ ω) (unrelated : ∀ j < s, ¬Related 𝓔 j X) (sub : C ⊆ checks 𝓔 X) (many : 2 * s ≤ #C + 1) :
    ∃ S ⊆ C, #S = s ∧ (spanOf S).dim = #S ∧ ∀ y ∈ 𝓔, y ∈ spanOf S → y ∈ S ∨ -y ∈ S := by
  induction s with
  | zero => exact ⟨∅, empty_subset C, rfl, Nat.le_zero.1 (dim_spanOf_le ∅), fun y m k => absurd (by simpa [spanOf] using k) (F.ne_zero m)⟩
  | succ s ih =>
    obtain ⟨S, inside, size, free, alone⟩ := ih (fun j lt => unrelated j (by omega)) (by omega)
    obtain ⟨z, m, new⟩ := exists_mem_notMem_of_card_lt_card (s := S ∪ S.image (-·)) (t := C)
      (by have := card_union_le S (S.image (-·)); have := card_image_le (s := S) (f := (-·)); omega)
    have check := mem_checks.1 (sub m)
    have out : z ∉ spanOf S := fun k => new (mem_union.2 ((alone z check.1 k).imp_right fun l => mem_image.2 ⟨_, l, neg_neg z⟩))
    have more := card_insert_of_notMem (mt (mem_union_left _) new)
    refine ⟨insert z S, insert_subset m inside, by omega, by rw [spanOf_insert, dim_sup_line out]; omega, fun y my k => ?_⟩
    rw [spanOf_insert] at k
    obtain ⟨a, rest⟩ := mem_sup_line.1 k
    by_cases a0 : a = 0
    · exact (alone y my (by simpa [a0] using rest)).imp mem_insert_of_mem mem_insert_of_mem
    by_cases zero : y - a • z = 0
    · obtain rfl := sub_eq_zero.1 zero
      rcases F.rigid z check.1 a my with e | e <;> simp [e]
    -- The rest involves some earlier vector `x`, and that is a relation.
    have involves (T : Finset (I → ZMod p)) (l : y - a • z ∈ spanOf T) : ∃ x ∈ T, ∃ b : ZMod p, b ≠ 0 ∧ y - a • z - b • x ∈ spanOf (T.erase x) := by
      induction T using Finset.induction_on with
      | empty => exact absurd (by simpa [spanOf] using l) zero
      | insert x T n ih =>
        rw [spanOf_insert] at l
        obtain ⟨b, l⟩ := mem_sup_line.1 l
        by_cases b0 : b = 0
        case neg => exact ⟨x, mem_insert_self x T, b, b0, by rwa [erase_insert n]⟩
        obtain ⟨x', mx, b, b0, t⟩ := ih (by simpa [b0] using l)
        exact ⟨x', mem_insert_of_mem mx, b, b0, Submodule.span_mono (coe_subset.2 (erase_subset_erase _ (subset_insert x T))) t⟩
    obtain ⟨x, mx, b, b0, t⟩ := involves S rest
    have whole : spanOf (S.erase x) ⊔ line x = spanOf S := by rw [← spanOf_insert, insert_erase mx]
    have eligible (v) (l : v ∈ S) := mem_checks.1 (sub (inside l))
    refine (unrelated #(S.erase x) (card_erase_le.trans_lt (by omega)) ⟨S.erase x,
      ⟨mem_powersetCard.2 ⟨fun v l => (eligible v (mem_of_mem_erase l)).1, rfl⟩, (independent_erase free mx).1⟩, _, t, (a, b), ⟨a0, b0⟩, (z, x),
      ⟨⟨check.1, (eligible x mx).1, by convert my using 1; abel⟩, (independent_erase free mx).2, whole ▸ out⟩, ?_⟩).elim
    exact sup_le (whole.le.trans (Submodule.span_le.2 fun v l => (eligible v l).2)) (line_le.2 check.2)

end EKEX.Ends
