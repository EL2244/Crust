import PolynomialFactoring.Rank.Types

/-!
# There are few types, and their sizes are powers of `n` (Lemma 10.4)

Both facts hold for points by assumption, and for tuples by choosing one entry at a time. The size of a type of objects
is the number of its codes, divided by the number of codes of one object.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω A B C : Type} [Fintype Ω] [Coding Ω A] [Coding Ω B] [Coding Ω C] (M : Coloring Ω) {l m : ℕ}

local notation "n" => size Ω
local notation "κ" => pointSlack Ω

/-- The size of the type of `a` over `b`, as a power of `n`. -/
def dim (a : A) (b : B) : ℝ := Real.logb (size Ω) {a' | M.Same (a, b) (a', b)}.ncard

theorem dim_eq [Fintype A] (a : A) (b : B) : M.dim a b = Real.logb n #(M.tp a b) := by
  rw [dim, ← Set.ncard_coe_finset]
  simp [tp]

theorem card_tp_pos [Fintype A] (a : A) (b : B) : (0 : ℝ) < #(M.tp a b) :=
  Nat.cast_pos.2 (card_pos.2 ⟨a, M.self_mem_tp a b⟩)

theorem card_tp_eq [Fintype A] (a : A) (b : B) : #(M.tp a b) = n ^ M.dim a b := by
  rw [dim_eq, Real.rpow_logb M.size_pos M.one_lt_size.ne' (M.card_tp_pos a b)]

theorem dim_nonneg (a : A) (b : B) : 0 ≤ M.dim a b := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  rw [dim_eq]
  exact Real.logb_nonneg M.one_lt_size (by exact_mod_cast card_pos.2 ⟨a, M.self_mem_tp a b⟩)

theorem dim_swap (a : A) (c : C) (b : B) : M.dim (a, c) b = M.dim (c, a) b := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  have := @Fintype.ofFinite C (Coding.finite Ω C)
  rw [dim_eq, dim_eq, card_equiv (t := M.tp (c, a) b) (Equiv.prodComm A C)]
  rintro ⟨x, y⟩
  change _ ↔ (y, x) ∈ _
  rw [mem_tp, mem_tp]
  exact ⟨fun h => by rearrange h, fun h => by rearrange h⟩

/-! ## Maps between tuples -/

section
variable {M} [M.Short 20 (Fin l → Ω)]

omit [M.Short 20 (Fin l → Ω)] in
@[invariant] theorem invariantMap_tail : M.InvariantMap () fun u : Fin (l + 1) → Ω => (Fin.tail u : Fin l → Ω) :=
  .tuple fun i => invariantMap_entry i.succ

@[invariant] theorem invariantMap_cons :
    M.InvariantMap () fun p : Ω × (Fin l → Ω) => (Fin.cons p.1 p.2 : Fin (l + 1) → Ω) :=
  .tuple fun i => by cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> invariant

@[invariant] theorem invariantMap_append [M.Short 20 (Fin m → Ω)] :
    M.InvariantMap () fun p : (Fin l → Ω) × (Fin m → Ω) => Fin.append p.1 p.2 :=
  .tuple fun i => by cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> invariant

omit [M.Short 20 (Fin l → Ω)] in
theorem append_determines (u : Fin l → Ω) (v : Fin m → Ω) : M.Determines (Fin.append u v) (u, v) :=
  .pair (.tuple fun i => by simpa using M.determines_entry (Fin.append u v) (Fin.castAdd m i))
    (.tuple fun i => by simpa using M.determines_entry (Fin.append u v) (Fin.natAdd l i))
end

theorem rel_given_iff {W : Fin l → Ω} {x y : Ω} : M.Rel.given W ![x] ![y] ↔ M.Same (x, W) (y, W) := by
  refine ⟨fun r => ⟨_, _, _, r, within_pair.2 ⟨⟨.inr, rfl, rfl⟩, .inl, rfl, rfl⟩⟩, fun ⟨_, _, _, r, within⟩ => ?_⟩
  obtain ⟨⟨π, hx, hy⟩, ρ, hu, hv⟩ := within_pair.1 within
  refine rel_of_entries r (Sum.rec (fun i => ⟨ρ i, congrFun hu i, congrFun hv i⟩) fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact ⟨π (0 : Fin 1), hx, hy⟩

/-! ## The product formula -/

section
variable [M.Short 25 A] [M.Short 25 B] [M.Short 25 C]

/-- Equation (10.1). -/
theorem card_tp_pair [Fintype A] [Fintype C] (a : A) (c : C) (b : B) :
    #(M.tp (a, c) b) = #(M.tp a b) * #(M.tp c (a, b)) := by
  have fibers : M.Invariant b fun x : A => #{p ∈ M.tp (a, c) b | p.1 = x} := by invariant
  have own : {p ∈ M.tp (a, c) b | p.1 = a} = (M.tp c (a, b)).image (Prod.mk a) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_image, mem_tp, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨y, by rearrange h, rfl, rfl⟩
    · rintro ⟨_, h, rfl, rfl⟩
      exact ⟨by rearrange h, rfl⟩
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := M.tp a b)
    fun p h => mem_coe.2 (mem_tp.2 (by rearrange mem_tp.1 (mem_coe.1 h))),
    ← sum_congr rfl fun x h => fibers (mem_tp.1 h), sum_const, smul_eq_mul]
  beta_reduce
  rw [own, card_image_of_injective _ fun _ _ e => congrArg Prod.snd e]

variable {M} in
theorem Determines.dim_le {b : B} {c : C} (h : M.Determines b c) (a : A) : M.dim a b ≤ M.dim a c := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  rw [dim_eq, dim_eq]
  exact Real.logb_le_logb_of_le M.one_lt_size (M.card_tp_pos a b)
    (Nat.cast_le.2 (card_le_card fun _ k => mem_tp.2 (h.same (mem_tp.1 k))))

omit [M.Short 25 A] [M.Short 25 B] in
variable {M} in
theorem Determines.dim_eq_zero {a : A} {b : B} (h : M.Determines b a) : M.dim a b = 0 := by
  have : {a' | M.Same (a, b) (a', b)} = {a} := Set.ext fun _ => ⟨fun k => (h.eq k).symm, fun e => e ▸ Same.refl _⟩
  simp [dim, this]

theorem dim_add_dim (a : A) (b : B) : M.dim a b + M.dim b () = M.dim (a, b) () := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  have := @Fintype.ofFinite B (Coding.finite Ω B)
  have unit : M.tp a (b, ()) = M.tp a b := Finset.ext fun _ => by
    rw [mem_tp, mem_tp]
    exact ⟨fun h => by rearrange h, fun h => by rearrange h⟩
  rw [dim_swap, dim_eq, dim_eq, dim_eq, card_tp_pair, unit, Nat.cast_mul,
    Real.logb_mul (M.card_tp_pos _ _).ne' (M.card_tp_pos _ _).ne', add_comm]

variable {M} in
theorem Determines.dim_add {a : A} {b : B} (h : M.Determines b a) : M.dim b a + M.dim a () = M.dim b () := by
  rw [dim_add_dim, dim_swap, ← dim_add_dim, h.dim_eq_zero, zero_add]

variable {M} in
theorem dim_congr {a : A} {b : B} (h : M.Determines b a) (k : M.Determines a b) : M.dim a () = M.dim b () := by
  linarith [h.dim_add, k.dim_add, M.dim_nonneg a b, M.dim_nonneg b a]
end

/-! ## Few types -/

/-- The loss for one entry, as a power of `n`. -/
def pointLoss : ℝ := 1 / 1000000 * (shortLength : ℝ)⁻¹

theorem pointLoss_pos : 0 < pointLoss := mul_pos (by norm_num) (inv_pos.2 (Nat.cast_pos.2 shortLength_pos))

theorem pointSlack_eq : κ = n ^ pointLoss := (Real.rpow_mul (Nat.cast_nonneg _) _ _).symm

include M in
theorem pointSlack_pos : 0 < κ := Real.rpow_pos_of_pos M.slack_pos _

theorem pointSlack_pow (l : ℕ) : κ ^ l = n ^ (l * pointLoss) := by
  rw [pointSlack_eq, mul_comm, Real.rpow_mul (show 0 ≤ n from Nat.cast_nonneg _), Real.rpow_natCast]

variable (A) in
theorem len_mul_pointLoss_le [short : M.Short 10 A] : len Ω A * pointLoss ≤ 1 / 1000000000 := by
  have le : (len Ω A : ℝ) * 1024 ≤ shortLength := by exact_mod_cast short.len_le
  have : (len Ω A : ℝ) / shortLength ≤ 1 / 1024 := by
    rw [div_le_iff₀ (Nat.cast_pos.2 shortLength_pos)]
    linarith
  rw [pointLoss, mul_left_comm, ← div_eq_mul_inv]
  linarith

theorem few_types_of_points [M.Short 20 B] (b : B) :
    ∃ T : Finset Ω, #T ≤ κ ∧ ∀ x, ∃ t ∈ T, M.Same (x, b) (t, b) := by
  obtain ⟨W, hW⟩ := exists_code (Ω := Ω) b
  obtain ⟨T, few, all⟩ := M.regular.few W (M.len_le B)
  exact ⟨T, few, fun x => (all x).imp fun t h => ⟨h.1, (M.determines_of_codes hW).same (M.rel_given_iff.1 h.2)⟩⟩

variable {M} in
theorem Short.tail {h : ℕ} (short : M.Short h (Fin (l + 1) → Ω)) : M.Short h (Fin l → Ω) :=
  .tuple ((Nat.mul_le_mul_right _ l.le_succ).trans short.len_le)

variable (l) in
theorem few_types_of_tuples [M.Short 22 B] (short : M.Short 22 (Fin l → Ω)) (b : B) :
    ∃ T : Finset (Fin l → Ω), #T ≤ κ ^ l ∧ ∀ x, ∃ t ∈ T, M.Same (x, b) (t, b) := by
  induction l with
  | zero => exact ⟨{![]}, by simp, fun x => ⟨x, mem_singleton.2 (Subsingleton.elim _ _), .refl _⟩⟩
  | succ l ih =>
    have := short.tail
    obtain ⟨T, few, all⟩ := ih this
    choose U fewU allU using fun t : Fin l → Ω => M.few_types_of_points (t, b)
    refine ⟨T.biUnion fun t => (U t).image fun s => Fin.cons s t, ?_, fun x => ?_⟩
    · calc _ ≤ ((∑ t ∈ T, #(U t) : ℕ) : ℝ) :=
            Nat.cast_le.2 (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
        _ ≤ ∑ _t ∈ T, κ := by rw [Nat.cast_sum]; exact sum_le_sum fun t _ => fewU t
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, pow_succ]
          exact mul_le_mul_of_nonneg_right few M.pointSlack_pos.le
    obtain ⟨t, ht, same⟩ := all (Fin.tail x)
    obtain ⟨y, same⟩ := same.extend (x 0)
    obtain ⟨s, hs, same'⟩ := allU t y
    have : M.Same ((x 0, (Fin.tail x : Fin l → Ω)), b) ((s, t), b) :=
      Same.trans (a' := ((y, t), b)) (by rearrange same) (by rearrange same')
    exact ⟨_, mem_biUnion.2 ⟨t, ht, mem_image_of_mem _ hs⟩,
      by simpa using (invariantMap_cons.mono (.unit M b ())).same this⟩

variable (A) in
theorem few_types [M.Short 22 A] [M.Short 22 B] (b : B) :
    ∃ T : Finset A, #T ≤ κ ^ len Ω A ∧ ∀ a, ∃ t ∈ T, M.Same (a, b) (t, b) := by
  obtain ⟨T, few, all⟩ := M.few_types_of_tuples (len Ω A) inferInstance b
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, le_trans (by simp) few, isEmptyElim⟩
  refine ⟨T.image fun t => epsilon fun a : A => Codes t a, (Nat.cast_le.2 card_image_le).trans few, fun a => ?_⟩
  obtain ⟨u, hu⟩ := exists_code (Ω := Ω) a
  obtain ⟨t, ht, same⟩ := all u
  obtain ⟨a', ha', same⟩ := Same.decode (show M.Same (b, u) (b, t) by rearrange same) hu
  exact ⟨a', mem_image.2 ⟨t, ht, Coding.unique (epsilon_spec (p := fun a : A => Codes t a) ⟨a', ha'⟩) ha'⟩,
    by rearrange same⟩

/-- Some type fills a good part of any set. -/
theorem exists_large_type [M.Short 22 A] [M.Short 22 B] (b : B) {S : Finset A} (nonempty : S.Nonempty) :
    ∃ a ∈ S, #S ≤ n ^ (len Ω A * pointLoss + M.dim a b) := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  obtain ⟨a, ha, largest⟩ := exists_max_image S (fun a => #(M.tp a b)) nonempty
  obtain ⟨T, few, all⟩ := M.few_types A b
  choose rep mem same using all
  have : #S ≤ #T * #(M.tp a b) := by
    rw [card_eq_sum_card_fiberwise (f := rep) (t := T) fun x _ => mem x, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun t _ => ?_
    rcases eq_empty_or_nonempty {x ∈ S | rep x = t} with e | ⟨x, hx⟩
    · simp [e]
    rw [mem_filter] at hx
    refine (card_le_card fun y hy => mem_tp.2 ((same x).trans ?_)).trans (largest x hx.1)
    rw [hx.2, ← (mem_filter.1 hy).2]
    exact (same y).symm
  refine ⟨a, ha, ?_⟩
  rw [Real.rpow_add M.size_pos, ← pointSlack_pow, ← card_tp_eq]
  exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_right few (Nat.cast_nonneg _))

/-- A type has an element whose type over a further parameter is nearly as large. -/
theorem exists_dim_le [M.Short 22 A] [M.Short 22 C] (a : A) (b : B) (c : C) :
    ∃ a', M.Same (a, b) (a', b) ∧ M.dim a b ≤ len Ω A * pointLoss + M.dim a' c := by
  have := @Fintype.ofFinite A (Coding.finite Ω A)
  obtain ⟨a', mem, large⟩ := M.exists_large_type c ⟨a, M.self_mem_tp a b⟩
  rw [card_tp_eq, Real.rpow_le_rpow_left_iff M.one_lt_size] at large
  exact ⟨a', mem_tp.1 mem, large⟩

/-! ## Sizes are powers of `n` -/

/-- `x` is an integer, up to the loss for `l` entries. -/
def NearInteger (l : ℕ) (x : ℝ) : Prop := ∃ k : ℤ, k ≤ x + l * pointLoss ∧ x ≤ k + l * pointLoss

theorem nearInteger_point [M.Short 25 (Fin l → Ω)] (x : Ω) (W : Fin l → Ω) : NearInteger 1 (M.dim x W) := by
  have pos := pointLoss_pos
  rcases M.regular.gap W x (M.len_le (Fin l → Ω)) with single | large
  · rw [Determines.dim_eq_zero ⟨fun y same => (single y (M.rel_given_iff.2 same.symm)).symm⟩]
    exact ⟨0, by simpa using pos.le⟩
  have lower : n ^ (1 : ℝ) ≤ n ^ (pointLoss + M.dim x W) := by
    rw [Real.rpow_one, Real.rpow_add M.size_pos, ← pointSlack_eq, ← card_tp_eq]
    exact large.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_card fun y h =>
      mem_tp.2 (M.rel_given_iff.1 (mem_filter.1 h).2).symm)) M.pointSlack_pos.le)
  have upper : n ^ M.dim x W ≤ n ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← card_tp_eq]
    exact Nat.cast_le.2 (card_le_univ _)
  rw [Real.rpow_le_rpow_left_iff M.one_lt_size] at lower upper
  exact ⟨1, by push_cast; constructor <;> linarith⟩

theorem nearInteger_tuple (u : Fin l → Ω) (short : M.Short 27 (Fin l → Ω)) : NearInteger l (M.dim u ()) := by
  induction l with
  | zero => exact ⟨0, by simp [Determines.dim_eq_zero (M := M) (.tuple (u := u) (b := ()) (·.elim0))]⟩
  | succ l ih =>
    have := short.tail
    have whole : M.Determines (u 0, (Fin.tail u : Fin l → Ω)) u := by
      simpa using (invariantMap_cons.mono (.unit M _ ())).determines (.refl M (u 0, (Fin.tail u : Fin l → Ω)))
    obtain ⟨j, hj⟩ := ih (Fin.tail u) this
    obtain ⟨k, hk⟩ := M.nearInteger_point (u 0) (Fin.tail u)
    rw [dim_congr whole ((M.determines_entry u 0).pair
      ((invariantMap_tail.mono (.unit M u ())).determines (.refl M u))), ← dim_add_dim]
    exact ⟨j + k, by push_cast at hk ⊢; constructor <;> linarith [hj.1, hj.2, hk.1, hk.2]⟩

theorem nearInteger_object [M.Short 28 A] (a : A) : NearInteger (5 * len Ω A) (M.dim a ()) := by
  obtain ⟨u, hu⟩ := exists_code (Ω := Ω) a
  obtain ⟨v, same, (large : _ ≤ len Ω A * pointLoss + _)⟩ := M.exists_dim_le u a u
  have : M.Short 27 (Fin (len Ω A + len Ω A) → Ω) := .code (A := A × A)
  have codes := (M.determines_of_codes hu).dim_add
  have small := (M.determines_of_codes hu).dim_le v
  rw [M.dim_eq v a, ← tp_eq same, ← dim_eq] at small
  obtain ⟨j, hj⟩ := M.nearInteger_tuple u inferInstance
  obtain ⟨k, hk⟩ := M.nearInteger_tuple (Fin.append v u) this
  rw [← dim_congr (append_determines v u) (by determined), ← dim_add_dim] at hk
  have : 0 ≤ len Ω A * pointLoss := mul_nonneg (Nat.cast_nonneg _) pointLoss_pos.le
  refine ⟨j + j - k, ?_⟩
  push_cast at hk ⊢
  constructor <;> linarith [hj.1, hj.2, hk.1, hk.2]

/-- The size of a type is very nearly a power of `n`. -/
theorem exists_nat_near_dim [M.Short 30 A] [M.Short 30 B] (a : A) (b : B) :
    ∃ k : ℕ, k ≤ M.dim a b + 1 / 2000000 ∧ M.dim a b ≤ k + 1 / 2000000 := by
  obtain ⟨j, hj⟩ := M.nearInteger_object b
  obtain ⟨k, hk⟩ := M.nearInteger_object (a, b)
  rw [← dim_add_dim] at hk
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hj hk
  have lb := M.len_mul_pointLoss_le B
  have lab := M.len_mul_pointLoss_le (A × B)
  have : (j : ℝ) < k + 1 := by linarith [hj.1, hk.2, M.dim_nonneg a b]
  obtain ⟨d, rfl⟩ := Int.le.dest (Int.lt_add_one_iff.1 (by exact_mod_cast this : j < k + 1))
  push_cast at hk
  exact ⟨d, by constructor <;> linarith [hj.1, hj.2, hk.1, hk.2]⟩

attribute [irreducible] dim

end PolynomialFactoring.Coloring
