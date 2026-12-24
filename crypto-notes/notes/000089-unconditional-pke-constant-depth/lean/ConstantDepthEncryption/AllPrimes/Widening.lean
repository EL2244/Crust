import ConstantDepthEncryption.NoErrors.Construction

/-!
# Why the tree widens so fast (Section 6.1)

A sharing among `Q` points cannot misfire much less often than `1 / Q`, and one misfire at any of Alice's guesses spoils an
execution. So the number of children of a node must exceed the number of nodes on its level, and it is squared from one level to
the next. Then all the levels contribute equally to the rate of misfires.
-/

noncomputable section

namespace ConstantDepthEncryption

open Finset

/-- Some `Q` elements of `F`, or all of them if there are fewer. -/
def somePoints (F : Type) [Fintype F] (Q : ℕ) : Finset F := (exists_subset_card_eq (min_le_right Q #(univ : Finset F))).choose

theorem card_somePoints {F : Type} [Fintype F] {Q : ℕ} (room : Q ≤ Nat.card F) : Nat.card (somePoints F Q) = Q := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, somePoints,
    (exists_subset_card_eq (min_le_right Q #(univ : Finset F))).choose_spec.2]
  simpa using room

variable {F : Type} [Field F] [Fintype F] {rules : List (Rule F)} {ℓ Q δ : ℕ}

/-- Levels with the given rules and with `Q`, `Q²`, `Q⁴`, … points. At each level, `α` times the number of points is `ℓ³`. -/
def widening (ℓ : ℕ) : List (Rule F) → (Q : ℕ) → List (Level F)
  | [], _ => []
  | r :: rules, Q => ⟨r, somePoints F Q, ℓ ^ 3 / Q⟩ :: widening ℓ rules (Q ^ 2)

theorem rules_widening : (widening ℓ rules Q).map Level.toRule = rules := by
  induction rules generalizing Q <;> simp [widening, *]

theorem rule_mem_of_mem_widening {l : Level F} (mem : l ∈ widening ℓ rules Q) : l.toRule ∈ rules := by
  simpa only [rules_widening] using List.mem_map_of_mem (f := Level.toRule) mem

theorem length_widening : (widening ℓ rules Q).length = rules.length := by
  rw [← List.length_map Level.toRule, rules_widening]

/-- If the field has room for the last level, it has room for the first and for the rest. -/
private theorem room_cons {c N : ℕ} (room : Q ^ 2 ^ (c + 1) ≤ N) : Q ≤ N ∧ (Q ^ 2) ^ 2 ^ c ≤ N :=
  ⟨(Nat.le_self_pow (by positivity) Q).trans room, by rwa [← pow_mul, ← pow_succ']⟩

theorem of_mem_widening (room : Q ^ 2 ^ rules.length ≤ Nat.card F) {l : Level F} (mem : l ∈ widening ℓ rules Q) :
    Q ≤ Nat.card l.points ∧ l.α = ℓ ^ 3 / Nat.card l.points := by
  induction rules generalizing Q with
  | nil => cases mem
  | cons r rules ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · simp only [card_somePoints (room_cons room).1, le_refl, and_self]
    · exact (ih (room_cons room).2 mem).imp_left (Nat.le_self_pow two_ne_zero Q).trans

theorem misfireRate_widening (pos : 0 < Q) (room : Q ^ 2 ^ rules.length ≤ Nat.card F) :
    misfireRate (widening ℓ rules Q) = rules.length * (ℓ ^ 3 / Q) := by
  induction rules generalizing Q with
  | nil => simp [widening, misfireRate]
  | cons r rules ih =>
    simp only [widening, misfireRate, card_somePoints (room_cons room).1, ih (by positivity) (room_cons room).2, List.length_cons]
    push_cast
    field_simp
    ring

theorem card_points_le (l : Level F) : Nat.card l.points ≤ Nat.card F := Finite.card_subtype_le _

theorem card_path_le {L : List (Level F)} (short : ∀ l ∈ L, l.length ≤ δ) :
    Nat.card (Path L) ≤ (Nat.card F ^ (δ + 1)) ^ L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨here, below⟩ := List.forall_mem_cons.1 short
    have masks : Nat.card l.Mask ≤ Nat.card F ^ δ :=
      l.card_mask_le.trans (by simpa using Nat.pow_le_pow_right Fintype.card_pos here)
    rw [Nat.card_prod, Nat.card_prod, ← mul_assoc, List.length_cons, pow_succ' _ L.length]
    exact Nat.mul_le_mul (Nat.mul_le_mul masks (card_points_le l)) (ih below)

/-- Start with `ℓ⁶` points, and take at most `c` levels of polynomials with at most `δ` coefficients. If the field has room for
the points, and a path is short, then the tree suits the scheme without errors. -/
theorem widening_fits {c m : ℕ} (short : ∀ r ∈ rules, r.length ≤ δ) (low : rules.length ≤ c) (hδ : δ ^ 2 ≤ ℓ)
    (hc : 256 * (c + 1) ≤ ℓ) (room : (ℓ ^ 6) ^ 2 ^ c ≤ Nat.card F) (small : (Nat.card F ^ (δ + 1)) ^ (c + 1) ≤ m) :
    Fits (widening ℓ rules (ℓ ^ 6)) m (ℓ ^ 2) ∧ 256 * misfireRate (widening ℓ rules (ℓ ^ 6)) < 1 := by
  have pos : 0 < ℓ := by omega
  have room : (ℓ ^ 6) ^ 2 ^ rules.length ≤ Nat.card F :=
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right two_pos low)).trans room
  have short l (mem : l ∈ widening ℓ rules (ℓ ^ 6)) : l.length ≤ δ := short _ (rule_mem_of_mem_widening mem)
  have large : 2 * ℓ ≤ Nat.card F :=
    calc 2 * ℓ ≤ ℓ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right ℓ (by omega)
      _ ≤ ℓ ^ 6 := Nat.pow_le_pow_right pos (by omega)
      _ ≤ _ := (Nat.le_self_pow (by positivity) _).trans room
  have powers {k} (le : k ≤ δ + 1) : Nat.card F ^ k ≤ m :=
    (Nat.pow_le_pow_right Nat.card_pos le).trans ((Nat.le_self_pow c.succ_ne_zero _).trans small)
  have field : Nat.card F ≤ m := by simpa only [pow_one] using powers (k := 1) (by omega)
  have one : (1 : ℝ) ≤ ℓ := by exact_mod_cast pos
  have first : (ℓ : ℝ) ^ 3 / (ℓ ^ 6 : ℕ) ≤ 1 / (256 * (c + 1)) :=
    calc _ = 1 / (ℓ : ℝ) ^ 3 := by push_cast; field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hc.trans (Nat.le_self_pow three_ne_zero ℓ))
  refine ⟨⟨fun l mem => ?_, field, fun l mem => powers (by have := short l mem; omega), ?_, ?_⟩, ?_⟩
  · -- The dealers suit their level, because `α Q = ℓ³` and `ℓ⁶ ≤ Q ≤ m`.
    obtain ⟨many, α_eq⟩ := of_mem_widening room mem
    have few := (card_points_le l).trans field
    have square := (Nat.pow_le_pow_left (short l mem) 2).trans hδ
    have := Nat.le_self_pow two_ne_zero l.length
    rw [α_eq]
    generalize Nat.card l.points = Q at many few
    have : (0 : ℝ) < Q := Nat.cast_pos.2 ((Nat.pow_pos pos).trans_le many)
    refine ⟨one_le_pow₀ one, l.length_pos, by omega, few, ?_, ?_, ?_⟩
    · exact le_trans (by gcongr) (first.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [c.cast_nonneg (α := ℝ)])))
    · calc (ℓ : ℝ) ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ one (by omega)
        _ = Q * (ℓ ^ 3 / Q) := by field_simp
        _ ≤ _ := by gcongr
    · calc (ℓ : ℝ) ^ 2 * l.length ^ 2 ≤ ℓ ^ 2 * ℓ := by gcongr; exact_mod_cast square
        _ = _ := by field_simp
  · refine (card_path_le short).trans (le_trans ?_ small)
    exact Nat.pow_le_pow_right (Nat.pow_pos Nat.card_pos) (by rw [length_widening]; omega)
  · have := Nat.le_self_pow δ.succ_ne_zero (Nat.card F)
    exact le_trans (pow_le_pow (by simp only [Nat.succ_eq_add_one] at this; omega) (Nat.pow_pos Nat.card_pos)
      (by rw [length_widening]; omega)) small
  · -- Each level adds `1 / ℓ³` to the rate of misfires.
    rw [misfireRate_widening (by positivity) room]
    calc 256 * (rules.length * _) ≤ 256 * (c * (1 / (256 * (c + 1)) : ℝ)) := by gcongr
      _ = c / (c + 1) := by field_simp
      _ < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)

end ConstantDepthEncryption
