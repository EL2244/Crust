import QuantumMerkle.Parameters
import QuantumMerkle.Tree.KnownLists

/-! # A potential for one puzzle (Section 5.2)

The attacker is allowed a fraction `θ_h` of each list at height `h`, and her progress is the largest share of an allowance
that she has used. A new tuple at height `h` is worth about `1 / (θ_h m)`. But large prizes are rare: while she is within her
allowances, the number of new tuples has second moment `O(2⁻ʰ θ_h²)`. So one more entry moves the potential by `O(1 / m)`
in root mean square, which is what limits a quantum query.

Where the paper follows the path from a leaf to the root, we use induction on the height of the tree. -/

noncomputable section
namespace QuantumMerkle
open Finset

/-! ## The allowances -/

/-- The fraction `θ_h` of a list at height `h` that the attacker is allowed. -/
def allowance (h : ℕ) : ℝ := 4 ^ (-(3 / 2 : ℝ) ^ h) / 2

theorem allowance_pos (h : ℕ) : 0 < allowance h := half_pos (Real.rpow_pos_of_pos (by norm_num) _)

theorem allowance_zero : allowance 0 = 1 / 8 := by
  rw [allowance, pow_zero, Real.rpow_neg_one]
  norm_num

theorem allowance_succ_sq (h : ℕ) : allowance (h + 1) ^ 2 = 2 * allowance h ^ 3 := by
  have power : ((4 : ℝ) ^ (-(3 / 2 : ℝ) ^ (h + 1))) ^ 2 = ((4 : ℝ) ^ (-(3 / 2 : ℝ) ^ h)) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast
    ring
  rw [allowance, allowance, div_pow _ 2 2, power]
  ring

private theorem allowance_le_of_le {h : ℕ} {x : ℝ} (le : x ≤ (3 / 2) ^ h) : allowance h ≤ (4 ^ x)⁻¹ / 2 := by
  rw [← Real.rpow_neg (by norm_num)]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg le)) zero_le_two

theorem allowance_le (h : ℕ) : allowance h ≤ 1 / 8 :=
  (allowance_le_of_le (one_le_pow₀ (by norm_num))).trans_eq (by norm_num)

/-- The depth is chosen so that the allowance at the root is less than one tuple. -/
theorem allowance_depth_le (ℓ : ℕ) : allowance (depth ℓ) ≤ (2 ^ ℓ)⁻¹ / 2 := by
  have power : (4 : ℝ) ^ (ℓ / 2 : ℝ) = 2 ^ ℓ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  exact power ▸ allowance_le_of_le (half_le_pow_depth ℓ)

namespace Setup
variable {ℓ h : ℕ} (S : Setup ℓ)

/-! ## The potential -/

/-- The share `q_u / (θ_h m)` of its allowance that the attacker has used at the top of a subtree. Tuples with equal labels
are matched at the same moment, so `N` of them count as `N²`. -/
def share (D : S.PartialTable h) (s : Targets S.Label h) : ℝ := (∑ a, (S.labelCount D s a : ℝ) ^ 2) / (allowance h * 2 ^ ℓ)

/-- The largest share at any node below the top. -/
def progress : {h : ℕ} → S.PartialTable h → Targets S.Label h → ℝ
  | _, _, .leaf => 0
  | _, D, .node _ child =>
    let best side := max (S.share (S.below side D) (child side)) (progress (S.below side D) (child side))
    max (best false) (best true)

/-- **Definition 5.3.** The potential is `1` minus the attacker's progress, and `0` once she knows a solution. -/
def potential (s : Targets S.Label h) (D : S.PartialTable h) : ℝ :=
  if (S.knownList D s).Nonempty then 0 else max 0 (1 - S.progress D s)

theorem progress_node (D : S.PartialTable (h + 1)) (a : S.Label) (child : Bool → Targets S.Label h) (side : Bool) :
    S.progress D (.node a child) =
      max (max (S.share (S.below side D) (child side)) (S.progress (S.below side D) (child side)))
        (max (S.share (S.below (!side) D) (child (!side))) (S.progress (S.below (!side) D) (child (!side)))) := by
  cases side
  exacts [rfl, max_comm _ _]

theorem progress_nonneg (D : S.PartialTable h) (s : Targets S.Label h) : 0 ≤ S.progress D s := by
  induction s with
  | leaf => exact le_rfl
  | node a child ih => exact le_max_of_le_left (le_max_of_le_right (ih false _))

theorem progress_empty (s : Targets S.Label h) : S.progress (fun _ => none) s = 0 := by
  induction s with
  | leaf => rfl
  | @node h a child ih =>
    have empty (side) : S.below side (fun _ => none : S.PartialTable (h + 1)) = fun _ => none := rfl
    simp [progress, empty, ih, share, labelCount, knownList_empty]

/-! ## The three steps of Lemma 5.4 -/

section Steps
variable {D : S.PartialTable h} {s : Targets S.Label h} {p : S.Position h}

/-- (5.3): in a list that is within its allowance, few tuples have a given random label. -/
theorem ex_labelCount_sq_le (within : S.share D s ≤ 1) :
    ((unif S.Label).ex fun a => (S.labelCount D s a : ℝ) ^ 2) ≤ allowance h := by
  have := allowance_pos h
  rw [ex_unif, S.card_label, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  exact (div_le_one (by positivity)).1 within

/-- **Step 1**, (5.4): few tuples are new, because each needs a known partner at every height below. -/
theorem ex_card_newTuples_sq_le (le : h ≤ depth ℓ) (within : S.progress D s ≤ 1) :
    ((unif (Entry ℓ)).ex fun σ => (#(S.newTuples D s p σ) : ℝ) ^ 2) ≤ 64 / 2 ^ h * allowance h ^ 2 := by
  induction s with
  | leaf =>
    refine (Law.ex_le_const _ fun σ => pow_le_one₀ (Nat.cast_nonneg _) ?_).trans (by norm_num [allowance_zero])
    refine Nat.cast_le_one.2 (card_le_one.2 fun z mem z' mem' => funext fun j => ?_)
    rw [show j = p.1 from Fin.ext (by omega), (mem_filter.1 mem).2, (mem_filter.1 mem').2]
  | @node h a child ih =>
    obtain ⟨i, x⟩ := p
    obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i
    simp only [S.progress_node D a child side, max_le_iff] at within
    have partners := (ex_unif_equiv (Equiv.subLeft a) _).trans_le (S.ex_labelCount_sq_le within.2.1)
    simp only [card_newTuples_node, Nat.cast_sum]
    calc _ ≤ allowance h * (unif (Entry ℓ)).ex fun σ => (#(S.newTuples (S.below side D) (child side) (j, x) σ) : ℝ) ^ 2 :=
          S.ex_new_le _ _ _ le (fun Z g => (∑ z ∈ Z, (S.labelCount (S.below (!side) D) (child (!side)) (a - g z) : ℝ)) ^ 2)
            fun Z _ scatters => scatters.ex_sum_sq_le Z partners
      _ ≤ allowance h * (64 / 2 ^ h * allowance h ^ 2) :=
          mul_le_mul_of_nonneg_left (ih side (by omega) within.1.2) (allowance_pos h).le
      _ = _ := by rw [allowance_succ_sq]; field_simp; ring

theorem share_update (unread : D p = none) (σ : Entry ℓ) : S.share (Function.update D p (some σ)) s =
    (∑ a, (S.labelCount D s a + #{z ∈ S.newTuples D s p σ | S.newLabel D p σ z = a} : ℝ) ^ 2) / (allowance h * 2 ^ ℓ) := by
  simp only [share, S.labelCount_update D s p σ unread, Nat.cast_add]

/-- **Step 2**: each share grows little. The allowance cancels: a new tuple is as rare as it is valuable. -/
theorem ex_share_growth_le (lt : h < depth ℓ) (unread : D p = none) (within : S.share D s ≤ 1)
    (lower : S.progress D s ≤ 1) :
    ((unif (Entry ℓ)).ex fun σ => cappedSq (S.share (Function.update D p (some σ)) s - S.share D s)) ≤
      144 / 2 ^ h / (2 ^ ℓ) ^ 2 := by
  have pos := allowance_pos h
  have growth := S.ex_new_le D s p lt _ fun Z _ scatters =>
    scatters.ex_growth_le Z pos (allowance_le h) (S.ex_labelCount_sq_le within)
  rw [S.card_label, Nat.cast_pow, Nat.cast_ofNat] at growth
  simp only [S.share_update unread]
  simp only [share, ← sub_div]
  refine growth.trans ((mul_le_mul_of_nonneg_left (S.ex_card_newTuples_sq_le lt.le lower) (by positivity)).trans_eq ?_)
  field_simp
  ring

/-- **Step 3**: the progress grows little, because the bounds of Step 2 form a geometric series. -/
theorem ex_progress_growth_le (le : h ≤ depth ℓ) (unread : D p = none) (within : S.progress D s ≤ 1) :
    ((unif (Entry ℓ)).ex fun σ => cappedSq (S.progress (Function.update D p (some σ)) s - S.progress D s)) ≤
      (288 - 288 / 2 ^ h) / (2 ^ ℓ) ^ 2 := by
  induction s with
  | leaf => simp [progress]
  | @node h a child ih =>
    obtain ⟨i, x⟩ := p
    obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i
    simp only [S.progress_node _ a child side, max_le_iff, below_update, below_not_update] at within ⊢
    have here := S.ex_share_growth_le (p := (j, x)) le unread within.1.1 within.1.2
    have lower := ih side (p := (j, x)) (by omega) unread within.1.2
    refine le_trans (Law.ex_mono _ fun σ => ?_)
      (((Law.ex_add _ _ _).trans_le (add_le_add here lower)).trans_eq (by field_simp; ring))
    refine (cappedSq_max_sub_max_le ..).trans ?_
    rw [sub_self, cappedSq_zero, add_zero]
    exact cappedSq_max_sub_max_le ..

theorem progress_le_progress_update (unread : D p = none) (σ : Entry ℓ) :
    S.progress D s ≤ S.progress (Function.update D p (some σ)) s := by
  induction s with
  | leaf => exact le_rfl
  | @node h a child ih =>
    obtain ⟨i, x⟩ := p
    obtain ⟨side, j, rfl⟩ := exists_eq_leafOf i
    simp only [S.progress_node _ a child side, below_update, below_not_update]
    refine max_le_max (max_le_max ?_ (ih side unread)) le_rfl
    have := allowance_pos h
    rw [S.share_update (D := S.below side D) (p := (j, x)) unread]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _)) 2) (by positivity)

/-- The potential falls by no more than the progress grows, unless a solution appears. -/
theorem potential_drop_sq_le (unread : D p = none) (σ : Entry ℓ) :
    (S.potential s D - S.potential s (Function.update D p (some σ))) ^ 2 ≤
      (#(S.newTuples D s p σ) : ℝ) ^ 2 + cappedSq (S.progress (Function.update D p (some σ)) s - S.progress D s) := by
  have before := S.progress_nonneg D s
  have after := S.progress_le_progress_update (s := s) unread σ
  simp only [potential, ← card_pos, S.card_knownList_update D s p σ unread]
  generalize S.progress D s = x, S.progress (Function.update D p (some σ)) s = x', #(S.knownList D s) = old,
    #(S.newTuples D s p σ) = new at *
  have capped := cappedSq_nonneg (x' - x)
  have unit : ((if 0 < old then 0 else max 0 (1 - x)) - if 0 < old + new then 0 else max 0 (1 - x')) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le, max_def, max_def]
    constructor <;> split_ifs <;> linarith
  rcases Nat.eq_zero_or_pos new with rfl | pos
  · refine le_add_of_nonneg_of_le (sq_nonneg _) (le_min unit (sq_le_sq' ?_ ?_)) <;>
      rw [add_zero, max_def, max_def] <;> split_ifs <;> linarith
  · exact le_add_of_le_of_nonneg (unit.trans (one_le_pow₀ (Nat.one_le_cast.2 pos))) capped

end Steps

/-! ## What the quantum argument uses -/

/-- The partial table contains the tuple with these entries. -/
def Knows (D : S.PartialTable h) (C : S.Candidate h) : Prop := ∀ j, D (j, (C j).1) = some (C j).2

variable (s : Targets S.Label (depth ℓ)) (D : S.PartialTable (depth ℓ))

theorem potential_nonneg : 0 ≤ S.potential s D := by
  unfold potential
  split_ifs <;> simp

theorem potential_le_one : S.potential s D ≤ 1 := by
  unfold potential
  split_ifs <;> simp [progress_nonneg]

theorem potential_empty : S.potential s (fun _ => none) = 1 := by simp [potential, knownList_empty, progress_empty]

theorem potential_eq_zero {C : S.Candidate (depth ℓ)} (knows : S.Knows D C) (solution : S.targetsOf C = s) :
    S.potential s D = 0 := by
  have entries : (S.restrict (S.fill D) fun j => (C j).1) = C := funext fun j => by simp [restrict, fill, knows j]
  exact ite_eq_left ⟨fun j => (C j).1, mem_filter.2 ⟨by rwa [mem_list, entries], fun j => by simp [knows j]⟩⟩

/-- **Lemma 5.4.** One more entry lowers the potential by at most `17 / m` in root mean square. -/
theorem ex_potential_drop_sq_le {p : S.Position (depth ℓ)} (unread : D p = none) :
    ((unif (Entry ℓ)).ex fun σ => (S.potential s D - S.potential s (Function.update D p (some σ))) ^ 2) ≤
      (17 / 2 ^ ℓ) ^ 2 := by
  rcases le_total 1 (S.progress D s) with spent | within
  · refine Law.ex_le_const _ fun σ => ?_
    simp [potential, spent, spent.trans (S.progress_le_progress_update unread σ), sq_nonneg]
  have root := pow_le_pow_left₀ (allowance_pos _).le (allowance_depth_le ℓ) 2
  calc _ ≤ 64 / 2 ^ depth ℓ * allowance (depth ℓ) ^ 2 + (288 - 288 / 2 ^ depth ℓ) / (2 ^ ℓ) ^ 2 := by
        refine (Law.ex_mono _ (S.potential_drop_sq_le unread)).trans ?_
        rw [Law.ex_add]
        exact add_le_add (S.ex_card_newTuples_sq_le le_rfl within) (S.ex_progress_growth_le le_rfl unread within)
    _ ≤ 64 / 2 ^ depth ℓ * ((2 ^ ℓ)⁻¹ / 2) ^ 2 + (288 - 288 / 2 ^ depth ℓ) / (2 ^ ℓ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left root (by positivity)) le_rfl
    _ = (17 / 2 ^ ℓ) ^ 2 - (1 + 272 / 2 ^ depth ℓ) / (2 ^ ℓ) ^ 2 := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)

end Setup
end QuantumMerkle
