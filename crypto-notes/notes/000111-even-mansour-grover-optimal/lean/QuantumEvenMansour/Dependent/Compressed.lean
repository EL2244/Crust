import QuantumEvenMansour.BadKeys.Properties
import QuantumEvenMansour.Basic.Reachable
import QuantumEvenMansour.Basic.Computable
import QuantumEvenMansour.Ties.Indicator

/-! # Discarding the bad keys almost commutes with a query

A compressed query is two compressions with a reading of the database between them. A classical query is a single
compression, between two readings. So both inherit part (b) of Proposition 11.3 from a compression. -/

noncomputable section
namespace QuantumEvenMansour.Dependent
open Finset Matrix Function Ties Blocks
open Fintype (card)
open scoped BigOperators
variable {ρ X ι κ α Key σ : Type} [Fintype ι] [Fintype κ] [Fintype α]

/-- The squared distance between two states. -/
def sqDist (h h' : α → ι → ℝ) : ℝ := ∑ I, sqLen (h I - h' I)

theorem sqDist_le (h h' h'' : α → ι → ℝ) : sqDist h h'' ≤ 2 * sqDist h h' + 2 * sqDist h' h'' := by
  simp only [sqDist, sqLen, mul_sum, ← sum_add_distrib, Pi.sub_apply]
  exact sum_le_sum fun I _ => sum_le_sum fun i _ => by linarith [sq_nonneg (h I i - 2 * h' I i + h'' I i)]

/-- An operation of the attacker that is controlled by the database. -/
def control (M : α → Matrix κ ι ℝ) (h : α → ι → ℝ) : α → κ → ℝ := fun I => M I *ᵥ h I

theorem sqDist_control {M : α → Matrix κ ι ℝ} (hM : ∀ I, IsContraction (M I)) (h h' : α → ι → ℝ) :
    sqDist (control M h) (control M h') ≤ sqDist h h' :=
  sum_le_sum fun I _ => by simpa only [control, ← mulVec_sub] using hM I _

omit [Fintype ι] in
theorem keep_apply (good : Database ρ X → Prop) (h : Database ρ X → ι → ℝ) (I : Database ρ X) (i : ι) :
    keep good h I i = ind (good I) * h I i := by
  by_cases hI : good I <;> simp [keep, hI]

omit [Fintype κ] in
theorem keep_control (good : Database ρ X → Prop) (M : Database ρ X → Matrix κ ι ℝ) (h : Database ρ X → ι → ℝ) :
    keep good (control M h) = control M (keep good h) := by
  funext I j
  simp only [keep_apply, control, mulVec, dotProduct, mul_sum, mul_left_comm]

variable [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] {s t w : ℕ} {η : ℝ}

theorem reachable_control {h : Database ρ X → ι → ℝ} {M : Database ρ X → Matrix κ ι ℝ} (hM : ∀ I, IsContraction (M I))
    (reach : Reachable s h) : Reachable s (control M h) := reach.map M hM

theorem reachable_keep {h : Database ρ X → ι → ℝ} (good : Database ρ X → Prop) (reach : Reachable s h) :
    Reachable s (keep good h) := by
  classical
  have : keep good h = control (fun I => diagonal fun _ => ind (good I)) h := by
    funext I i
    rw [keep_apply, control, mulVec_diagonal]
  rw [this]
  exact reach.map _ fun I => isContraction_diagonal fun _ => (abs_of_nonneg (ind_nonneg _)).trans_le (ind_le_one _)

theorem sqDist_compressAt (x : ι → Option (Point ρ X)) (h h' : Database ρ X → ι → ℝ) :
    sqDist (compressAt x h) (compressAt x h') = sqDist h h' := by
  simp only [sqDist, sqLen, Pi.sub_apply, compressAt]
  refine sum_comm.trans (Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm)
  cases x i with
  | none => rfl
  | some x => exact (congrArg sqLen (compress_sub x (h · i) (h' · i))).symm.trans (sqLen_compress x _)

/-! ## Permutation queries -/

open Classical in
/-- Reads the answers from the decompressed database. -/
def reading (x : ι → Point ρ X) (φ : ι → X → ℝ) (I : Database ρ X) : Matrix ι ι ℝ :=
  diagonal fun i => read (x i).2 (φ i) (I (x i).1)

omit [Fintype ρ] [DecidableEq ρ] in
theorem isContraction_reading (x : ι → Point ρ X) {φ : ι → X → ℝ} (hφ : ∀ i y, |φ i y| ≤ 1) (I : Database ρ X) :
    IsContraction (reading x φ I) := by
  classical
  exact isContraction_diagonal fun i => by unfold read; split_ifs <;> simp [hφ]

/-- The compressed query cpO. -/
def compressedQuery (x : ι → Point ρ X) (φ : ι → X → ℝ) (h : Database ρ X → ι → ℝ) : Database ρ X → ι → ℝ :=
  compressAt (some ∘ x) (control (reading x φ) (compressAt (some ∘ x) h))

omit [Fintype ρ] in
theorem compressedQuery_apply (x : ι → Point ρ X) (φ : ι → X → ℝ) (h : Database ρ X → ι → ℝ) (I : Database ρ X) (i : ι) :
    compressedQuery x φ h I i = compress (x i) (fun I => read (x i).2 (φ i) (I (x i).1) * compress (x i) (h · i) I) I := by
  classical
  simp only [compressedQuery, compressAt, control, reading, mulVec_diagonal, Function.comp_apply, Option.elim_some]

theorem reachable_compressedQuery {h : Database ρ X → ι → ℝ} (x : ι → Point ρ X) {φ : ι → X → ℝ} (hφ : ∀ i y, |φ i y| ≤ 1)
    (reach : Reachable s h) : Reachable (s + 2) (compressedQuery x φ h) :=
  (reachable_control (isContraction_reading x hφ) (reach.compress _)).compress _

/-! ## Classical queries -/

/-- A classical query, with the transcript kept as round `c` of the database. -/
def classicalAt (c : ρ) (x : κ → Bool × X) (h : Database ρ X → ι ⊕ κ → ℝ) : Database ρ X → ι ⊕ κ × X → ℝ :=
  fun I => classicalQuery x (fun τ => h (update I c τ)) (I c)

/-- Compression spreads the amplitude of a table without `x` evenly over its extensions. -/
theorem compressTable_fresh {x : Bool × X} {y : X} {τ : Table X} (matching : IsMatching τ) (mem : entry x y ∈ τ)
    (g : Table X → ℝ) :
    √(card X - #(forget x τ)) * compressTable x (fun τ => ind (¬Recorded τ x) * g τ) τ = g (τ.erase (entry x y)) := by
  obtain ⟨J, small, fresh, hy, rfl⟩ : ∃ J, IsMatching J ∧ ¬Recorded J x ∧ y ∈ free x J ∧ insert (entry x y) J = τ :=
    ⟨forget x τ, matching.mono (filter_subset _ _), not_recorded_forget, mem_free_forget matching mem,
      insert_forget matching mem⟩
  have recorded (y : X) : Recorded (insert (entry x y) J) x := ⟨y, mem_insert_self _ _⟩
  have room := (Real.sqrt_pos.2 (card_free_pos small fresh)).ne'
  rw [compressTable, forget_insert fresh, sum_mirror small fresh, mirror_insert small fresh hy, ← card_free x small,
    erase_insert fun h => fresh ⟨y, h⟩]
  simp only [recorded, fresh, not_true, not_false_iff, ind_true, ind_false, zero_mul, sum_const_zero]
  field_simp
  ring

omit [Fintype ρ] in
/-- A classical query discards the databases that already hold its point, decompresses there, and reads the answer. -/
theorem classicalAt_eq [Nonempty X] (c : ρ) (x : κ → Bool × X) :
    ∃ (before : Database ρ X → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (x' : ι ⊕ κ → Option (Point ρ X))
      (after : Database ρ X → Matrix (ι ⊕ κ × X) (ι ⊕ κ) ℝ), (∀ I, IsContraction (before I)) ∧
      (∀ I, IsContraction (after I)) ∧ ∀ h, classicalAt c x h = control after (compressAt x' (control before h)) := by
  classical
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  let factor (τ : Table X) : ι ⊕ κ × X → ℝ := Sum.elim (fun _ => 1) fun p =>
    ind (IsMatching τ ∧ entry (x p.1) p.2 ∈ τ) * (√(card X - #(forget (x p.1) τ)) / √(card X))
  let after (I : Database ρ X) : Matrix (ι ⊕ κ × X) (ι ⊕ κ) ℝ :=
    of fun j i => ind (Sum.map id Prod.fst j = i) * factor (I c) j
  have after_apply (I v j) : (after I *ᵥ v) j = factor (I c) j * v (Sum.map id Prod.fst j) := by
    simp only [after, mulVec, dotProduct, of_apply, mul_assoc, sum_ind_mul]
  refine ⟨fun I => diagonal (Sum.elim (fun _ => 1) fun i => ind (¬Recorded (I c) (x i))),
    Sum.elim (fun _ => none) fun i => some (c, x i), after, fun I => isContraction_diagonal ?_, fun I v => ?_, fun h => ?_⟩
  · rintro (i | i)
    exacts [abs_one.le, (abs_of_nonneg (ind_nonneg _)).trans_le (ind_le_one _)]
  · simp only [sqLen, after_apply, factor, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      Sum.map_inl, Sum.map_inr, id, one_mul, mul_assoc, ind_mul_sq, ← sum_mul]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    rw [sum_ind_eq]
    · refine (ind_mul_le _ (sq_nonneg _)).trans (sq_mul_le_of_abs_le_one ?_ _)
      rw [abs_of_nonneg (by positivity), div_le_one (Real.sqrt_pos.2 hN)]
      exact Real.sqrt_le_sqrt (sub_le_self _ (Nat.cast_nonneg _))
    · intro y _ y' _ h h'
      have := h.1 _ h.2 _ h'.2
      cases hb : (x i).1 <;> simpa [entry, hb] using this
  · funext I j
    rw [control, after_apply]
    obtain i | ⟨i, y⟩ := j
    · simp [classicalAt, classicalQuery, factor, compressAt, control, mulVec_diagonal]
    · simp only [classicalAt, classicalQuery, factor, compressAt, control, mulVec_diagonal, Sum.map_inr, Sum.elim_inr,
        Option.elim_some, compress, update_self]
      split_ifs with new
      · rw [ind_pos new, one_mul, div_mul_eq_mul_div, compressTable_fresh new.1 new.2 fun τ => h (update I c τ) (.inr i)]
      · rw [ind_neg new, zero_mul, zero_mul]

/-! ## Both almost commute with discarding the bad keys -/

variable [AddCommGroup X] [Fintype Key] [Nonempty Key] {round : σ → ℕ → ρ} {key : σ → Key → ℕ → X}
  {good : Key → Database ρ X → Prop}

theorem commutes_compressedQuery (rule : IsGoodRule w round key t η good) {h : Database ρ X → ι → ℝ} (reach : Reachable s h)
    (lt : s < t) (x : ι → Point ρ X) {φ : ι → X → ℝ} (hφ : ∀ i y, |φ i y| ≤ 1) :
    𝔼 K : Key, sqDist (keep (good K) (compressedQuery x φ h)) (compressedQuery x φ (keep (good K) h)) ≤ 4 * η := by
  have contraction := isContraction_reading x hφ
  let middle := control (reading x φ) (compressAt (some ∘ x) h)
  have first := rule.commutes ι h (some ∘ x) (reach.mono lt.le)
  have second := rule.commutes ι middle (some ∘ x) ((reachable_control contraction (reach.compress _)).mono lt)
  calc _ ≤ 𝔼 K : Key,
        (2 * sqDist (keep (good K) (compressAt (some ∘ x) middle)) (compressAt (some ∘ x) (keep (good K) middle)) +
          2 * sqDist (keep (good K) (compressAt (some ∘ x) h)) (compressAt (some ∘ x) (keep (good K) h))) := by
        refine expect_le_expect fun K _ => (sqDist_le _ (compressAt (some ∘ x) (keep (good K) middle)) _).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
        rw [compressedQuery, sqDist_compressAt, keep_control]
        exact sqDist_control contraction _ _
    _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        unfold sqDist
        linarith

theorem reachable_classicalAt {h : Database ρ X → ι ⊕ κ → ℝ} (c : ρ) (x : κ → Bool × X) (reach : Reachable s h) :
    Reachable (s + 1) (classicalAt c x h) := by
  obtain ⟨before, x', after, hb, ha, same⟩ := classicalAt_eq (ι := ι) c x
  rw [same]
  exact reachable_control ha ((reachable_control hb reach).compress x')

theorem commutes_classicalAt (rule : IsGoodRule w round key t η good) {h : Database ρ X → ι ⊕ κ → ℝ} (reach : Reachable t h)
    (c : ρ) (x : κ → Bool × X) :
    𝔼 K : Key, sqDist (keep (good K) (classicalAt c x h)) (classicalAt c x (keep (good K) h)) ≤ η := by
  obtain ⟨before, x', after, hb, ha, same⟩ := classicalAt_eq (ι := ι) c x
  refine le_trans (expect_le_expect fun K _ => ?_) (rule.commutes _ _ x' (reachable_control hb reach))
  simp only [same, keep_control]
  exact sqDist_control ha _ _

end QuantumEvenMansour.Dependent
