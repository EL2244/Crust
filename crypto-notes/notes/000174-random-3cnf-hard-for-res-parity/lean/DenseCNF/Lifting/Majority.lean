import DenseCNF.Lifting.Gadgets
import DenseCNF.Differs
import Shared.ProofSystems.Resolution.Width
/-!
# Composing a formula with the majority of five bits (Section 11.2)
-/
noncomputable section
namespace DenseCNF.Blocks
open ProofSystems Finset
variable {V : Type}

/-- The strings whose majority is `z` for both values of the marked bit. -/
def settling (z : Bool) (marked : Fin 5) : Finset (Fin 5 → Bool) :=
  {x | ∀ b, majority (Function.update x marked b) = z}

/-- **Lemma 11.4 (a).** There are ten settling strings, and no form in the unmarked bits is constant on nine. -/
theorem stifling_majority : Stifling (1 / 5) majority := by
  have count : ∀ z marked, #(settling z marked) = 10 ∧ ∀ s : Finset (Fin 5), s.Nonempty → marked ∉ s →
      ∀ c, #{x ∈ settling z marked | ∑ j ∈ s, bit (x j) = c} ≤ 8 := by decide +kernel
  intro z marked
  obtain ⟨ten, eight⟩ := count z marked
  refine ⟨unifOn (settling z marked) (card_pos.1 (by omega)), fun s nonempty unmarked c => ?_, fun x hx => ?_⟩
  · have := (Nat.cast_le (α := ℝ)).2 (eight s nonempty unmarked c)
    rw [pr_unifOn, ten]; push_cast at this ⊢; linarith
  · exact (mem_filter.1 (support_unifOn _ _ ▸ hx)).2

/-- A formula that needs large width has an extendible family that falsifies no clause (Atserias and Dalmau). -/
theorem exists_extendible [DecidableEq V] {F : CNF V} {L : ℕ}
    (wide : ¬∃ lines, Resolution.Refutation F lines ∧ lines.WidthAtMost L) :
    ∃ H : Finset V → (V → Bool) → Prop, Extendible L H ∧ ∀ T z, H T z → ∀ C ∈ F, (∀ l ∈ C, l.1 ∈ T) → C.Holds z := by
  obtain ⟨H, game⟩ := Resolution.consistent_of_not_narrow wide
  refine ⟨fun T z => H (T.toList.map fun v => (v, z v)), ⟨by simpa using game.empty, ?_, ?_⟩, ?_⟩
  · exact fun T T' z z' member fewer same => game.forget _ _ member fun l => by
      simp only [List.mem_map, mem_toList]; grind
  · intro T z i member room new
    obtain ⟨b, extended⟩ := game.extend _ member (by simpa) i
    exact ⟨b, game.forget _ _ extended fun l => by simp only [List.mem_map, mem_toList, List.mem_cons]; grind⟩
  · intro T z member C hC within
    by_contra fails
    refine game.safe _ member C hC fun l hl => List.mem_map.2 ⟨l.1, mem_toList.2 (within l hl), ?_⟩
    rw [Bool.eq_not_of_ne fun true_literal => fails ⟨l, hl, true_literal⟩]

/-- A block assignment that falsifies a clause of the lift encodes one that falsifies a clause of `F`. -/
theorem holds_of_isLift {F : CNF V} {Φ : CNF (V × Fin 5)} (lift : IsLift F Φ) {T : Finset V} {x : V × Fin 5 → Bool}
    (safe : ∀ C ∈ F, (∀ l ∈ C, l.1 ∈ T) → C.Holds fun v => majority fun i => x (v, i)) :
    ∀ D ∈ Φ, (∀ l ∈ D, l.1.1 ∈ T) → D.Holds x := by
  classical
  obtain ⟨write, rfl, correct⟩ := lift
  intro D hD within
  obtain ⟨C, hC, hD⟩ := List.mem_flatMap.1 hD
  by_cases! assigned : ∀ l ∈ C, l.1 ∈ T
  · exact (correct C hC x).2 (safe C hC assigned) D hD
  -- A block outside `T` can be set so as to satisfy `C`, and `D` does not see it.
  obtain ⟨l, hl, outside⟩ := assigned
  have unanimous : ∀ b, majority (fun _ => b) = b := by decide
  obtain ⟨k, hk, true_literal⟩ :=
    (correct C hC fun v => if v.1 ∈ T then x v else l.2).2 ⟨l, hl, by simp [outside, unanimous]⟩ D hD
  exact ⟨k, hk, by simpa [within k hk] using true_literal⟩

/-! ## One way to write the lift -/

/-- One clause for each way of making all the literals false. -/
def liftClause : Clause V → CNF (V × Fin 5)
  | [] => [[]]
  | l :: C => (toList {s | majority s ≠ l.2}).flatMap fun s => (liftClause C).map (differs (l.1, ·) s ++ ·)

theorem forall_mem_liftClause_cons {l : Literal V} {C : Clause V} {P : Clause (V × Fin 5) → Prop} :
    (∀ D ∈ liftClause (l :: C), P D) ↔ ∀ s, majority s ≠ l.2 → ∀ D ∈ liftClause C, P (differs (l.1, ·) s ++ D) := by
  simp only [liftClause, List.forall_mem_flatMap, List.forall_mem_map, mem_toList, mem_filter, mem_univ, true_and]

theorem holds_liftClause (C : Clause V) (x : V × Fin 5 → Bool) :
    (liftClause C).Holds x ↔ C.Holds fun v => majority fun i => x (v, i) := by
  induction C with
  | nil => simp [liftClause, CNF.Holds]
  | cons l C ih =>
    simp only [Clause.holds_cons, ← ih, CNF.Holds, forall_mem_liftClause_cons, holds_differs_append]
    exact ⟨fun h => or_iff_not_imp_left.2 fun wrong D hD => h _ wrong D hD rfl, by grind⟩

theorem length_liftClause (C : Clause V) : (liftClause C).length = 16 ^ C.length := by
  have half : ∀ b, #{s | majority s ≠ b} = 16 := by decide +kernel
  induction C with
  | nil => rfl
  | cons l C ih =>
    rw [liftClause, List.length_flatMap, sum_map_toList, sum_const_nat fun _ _ => (List.length_map _).trans ih, half,
      List.length_cons, pow_succ']

/-- Each of these clauses has the five bits of each block of `C`, and no others. -/
theorem liftClause_within (C : Clause V) :
    ∀ D ∈ liftClause C, D.length = 5 * C.length ∧ ∀ l ∈ D, l.1.1 ∈ C.map Prod.fst := by
  induction C with
  | nil => simp [liftClause]
  | cons l C ih =>
    refine forall_mem_liftClause_cons.2 fun s _ D hD => ⟨by simp [differs, (ih D hD).1]; omega, ?_⟩
    exact List.forall_mem_append.2 ⟨List.forall_mem_ofFn_iff.2 fun _ => .head _,
      fun k hk => .tail _ ((ih D hD).2 k hk)⟩

def lift (F : CNF V) : CNF (V × Fin 5) := F.flatMap liftClause

theorem isLift_lift (F : CNF V) : IsLift F (lift F) := ⟨liftClause, rfl, fun C _ => holds_liftClause C⟩

theorem widthAtMost_lift {F : CNF V} {k : ℕ} (h : F.WidthAtMost k) : (lift F).WidthAtMost (5 * k) :=
  List.forall_mem_flatMap.2 fun C hC D hD => (liftClause_within C D hD).1.trans_le (Nat.mul_le_mul_left 5 (h C hC))

theorem length_lift_le {F : CNF V} {k : ℕ} (h : F.WidthAtMost k) : (lift F).length ≤ 16 ^ k * F.length := by
  have each : ∀ n ∈ F.map fun C => (liftClause C).length, n ≤ 16 ^ k :=
    List.forall_mem_map.2 fun C hC => (length_liftClause C).trans_le (Nat.pow_le_pow_right (by omega) (h C hC))
  simpa [lift, mul_comm] using List.sum_le_length_nsmul _ _ each

end DenseCNF.Blocks
