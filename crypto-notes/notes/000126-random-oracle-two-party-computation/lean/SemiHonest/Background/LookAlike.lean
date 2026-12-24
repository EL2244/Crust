import SemiHonest.Background.Cheap
import SemiHonest.Statements

/-!
# Experiments that look alike

Looking alike to few queries obeys the same rules as being close in statistical distance, and without an oracle the two
notions coincide.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

variable {Z V α β : Type} {T T' : ℕ} {δ δ' : ℝ} {μ ν ρ : Law ((Z → V) × α)}

namespace LookAlike

theorem of_close (h : Close δ μ ν) : LookAlike T δ μ ν := fun _ _ => h _

theorem one : LookAlike T 1 μ ν := of_close (close_one μ ν)

theorem nonneg (h : LookAlike T δ μ ν) : 0 ≤ δ := (abs_nonneg _).trans (h (fun _ => .ret true) fun _ => trivial)

theorem symm (h : LookAlike T δ μ ν) : LookAlike T δ ν μ := fun D few => (abs_sub_comm _ _).trans_le (h D few)

theorem trans (h : LookAlike T δ μ ν) (h' : LookAlike T δ' ν ρ) : LookAlike T (δ + δ') μ ρ :=
  fun D few => (abs_sub_le _ _ _).trans (add_le_add (h D few) (h' D few))

theorem mono (h : LookAlike T δ μ ν) (fewer : T' ≤ T) (le : δ ≤ δ') : LookAlike T' δ' μ ν :=
  fun D few => (h D fun a => (few a).mono fewer).trans le

/-- A function may be applied to the sample. -/
theorem map (h : LookAlike T δ μ ν) (f : α → β) :
    LookAlike T δ (μ.map fun w => (w.1, f w.2)) (ν.map fun w => (w.1, f w.2)) :=
  fun D few => h (fun a => D (f a)) fun _ => few _

/-- The two experiments may start with the same random choice. -/
theorem bind (ξ : Law β) {μ ν : β → Law ((Z → V) × α)} (h : ∀ b, LookAlike T δ (μ b) (ν b)) :
    LookAlike T δ (ξ.bind μ) (ξ.bind ν) :=
  fun D few => ξ.abs_ex_sub_le_const fun b => h b D few

/-- A distinguisher need not ask any query, so the samples alone are statistically close. -/
theorem close_snd (h : LookAlike T δ μ ν) : Close δ (μ.map Prod.snd) (ν.map Prod.snd) := fun E => by
  simpa using h (fun a => .ret (decide (E a))) fun _ => trivial

end LookAlike

theorem no_oracle_is_statistical : NoOracleIsStatistical := by
  intro Z V α T δ μ ν empty
  refine ⟨fun h => ?_, .of_close⟩
  have restore (ρ : Law ((Z → V) × α)) : ((ρ.map Prod.snd).map fun a => (fun z => empty.elim z, a)) = ρ := by
    rw [Law.map_map]
    exact Eq.trans (ρ.map_congr (g := fun w => w) fun w => by exact Prod.ext (funext fun z => empty.elim z) rfl) ρ.map_id
  rw [← restore μ, ← restore ν]
  exact h.close_snd.map _

/-- Toss the coins for every sample that can occur, in advance. This leaves a deterministic distinguisher. -/
theorem coins_do_not_help : CoinsDoNotHelp := fun _ _ _ _ _ _ _ h A few =>
  h.test (g := fun a H => (A a).pr (·.run H = true)) fun a => ⟨fun H => (A a).map (·.run H), ⟨A a, few a, fun _ => rfl⟩, fun _ => rfl⟩

end SemiHonest
