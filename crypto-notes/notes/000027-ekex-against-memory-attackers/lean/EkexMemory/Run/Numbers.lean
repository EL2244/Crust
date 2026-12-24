import EkexMemory.Run.Model
import EkexMemory.Definitions.Parameters
import EkexMemory.Dialogue.Main
import EkexMemory.Decoding.Main
import EkexMemory.Decoding.Batch
import EKEX.DirectProduct.Patterns

/-! # How many runs of eKEX-402 are kept, and how many are hidden -/

noncomputable section
namespace EkexMemory
open EKEX Finset

namespace Parameters

/-- The final phase has the numbers of eKEX-402. -/
structure HasNumbers (P : Parameters) : Prop where
  rounds : 0 < P.last
  strategy : P.strategy = EkexMemory.strategy
  samples : P.ℓ₁ = 2010 ∧ P.ℓ₂ = 32 ∧ P.samples = 63360
  room : 2042 ≤ P.n P.last

namespace HasNumbers
variable {P : Parameters} (N : P.HasNumbers)
include N

/-- The samples under one coset can almost always be decoded. -/
theorem loud (j : Bool) : (P.noiseLaw.pr fun d => ¬P.Quiet d j) ≤ 0.00226 := by
  obtain ⟨-, -, numbers, room⟩ := N
  obtain ⟨last, n, excess, ℓ₁, ℓ₂, ν⟩ := P
  obtain ⟨rfl, rfl, rfl⟩ : ℓ₁ = 2010 ∧ ℓ₂ = 32 ∧ ν = 63360 := numbers
  rw [noiseLaw, Law.pr_prod]
  exact Law.ex_le_const _ fun w => pr_not_decodable room (w j)

theorem quiet : 0.99548 ≤ P.quiet := by
  have := (P.noiseLaw.pr_le_add (E := fun d => ¬∀ j, P.Quiet d j) fun d h => not_and_or.1 (mt Bool.forall_bool.2 h)).trans
    (add_le_add (N.loud false) (N.loud true))
  rw [Law.pr_not] at this
  unfold Parameters.quiet
  linarith

theorem agrees : 0.7371792 ≤ P.strategy.agrees := by rw [N.strategy]; exact agreement_mem.1

/-- A run is hidden with this probability, for both bits. -/
theorem hidden : 0.73384 ≤ P.strategy.agrees * P.quiet := by nlinarith [N.agrees, N.quiet]

/-- How often Bob keeps a run in which Alice decodes correctly. -/
theorem talk_kept (s : Story P.last) :
    0.7371792 ≤ (s.talk P.strategy s.plain).pr (·.2 ≠ none) ∧ (s.talk P.strategy s.plain).pr (·.2 ≠ none) ≤ 0.7377978 := by
  have either : ∀ (g : Option Bool) (a : Bool), g ≠ none ↔ g = some a ∨ g = some (!a) := by decide
  rw [N.strategy, Story.talk, Law.pr_map, Law.pr_congr _ fun d => either _ s.a, Law.pr_or_of_disjoint _ fun d h => by simp_all]
  have right := pr_agreeing s.right
  have wrong := pr_disagreeing s.right
  have nonneg := (shortMessages EkexMemory.strategy (P.last + 1) s.a (s.alice.knows s.plain) s.bob.knows).pr_nonneg (·.2 = some (!s.a))
  constructor <;> linarith [agreement_mem.1, agreement_mem.2]

theorem kept_le (a : Bool) : ((P.planLaw a).pr fun x => x.verdict ≠ .discarded) ≤ 0.7384 := by
  simp only [ne_eq, Plan.verdict_discarded]
  exact (P.pr_guess_le (N.loud a) (x := 0.7377978) (y := 1) (by norm_num) (· ≠ none) (fun s _ => (N.talk_kept s).2)
    fun _ _ _ => Law.pr_le_one ..).trans (by norm_num)

theorem le_kept (a : Bool) : 0.7355 ≤ (P.planLaw a).pr fun x => x.verdict ≠ .discarded := by
  have := P.pr_guess_le (N.loud a) (x := 0.2628208) (y := 1) (by norm_num) (fun g => ¬g ≠ none)
    (fun s _ => by rw [Law.pr_not]; linarith [(N.talk_kept s).1]) fun _ _ _ => Law.pr_le_one ..
  rw [Law.pr_not] at this
  simp only [ne_eq, Plan.verdict_discarded] at this ⊢
  linarith

theorem disagreeing_le (a : Bool) : ((P.planLaw a).pr fun x => x.verdict = .disagreeing) ≤ 0.000625 := by
  rw [Law.pr_congr_support (F := fun x => x.guess = some (!a)) _ fun x h => by
    obtain ⟨s, c, rfl, rfl⟩ := of_planLaw h; exact Plan.verdict_disagreeing _]
  refine (P.pr_guess_le (N.loud a) (x := 0.0006185) (y := 0.00216) (by norm_num) (· = some (!a)) ?_ ?_).trans (by norm_num)
  · rintro s rfl; rw [N.strategy, Story.talk, Law.pr_map]; exact pr_disagreeing s.right
  · rintro s v rfl; rw [N.strategy, Story.talk, Law.pr_map]; exact pr_disagreeing_always

/-- **A batch fails** with probability at most 0.0022. -/
theorem failure (valid : P.Valid) (batch : P.runs = 400 ∧ P.fewest = 269 ∧ P.most = 336) :
    (P.protocol.batch.pr fun B => ¬P.protocol.Accepts B) ≤ 0.0022 := by
  have accepted := valid.model.ex_accepted fun _ => 1
  simp only [Law.ex_const, ← Law.pr_eq] at accepted
  rw [Law.pr_not, accepted, sub_le_comm]
  refine Law.const_le_ex _ fun a => ?_
  rw [sub_le_comm, ← Law.pr_not]
  have := pr_not_accepted_le (ι := Fin P.runs) (by simpa using batch.1) (fun i => P.planLaw (a i)) (fun _ x => x.verdict ≠ .discarded)
    (fun _ x => x.verdict = .disagreeing) (fun _ => N.le_kept _) (fun _ => (N.kept_le _).trans (by norm_num)) fun _ => N.disagreeing_le _
  rwa [← batch.2.1, ← batch.2.2] at this

end HasNumbers
end Parameters

theorem eKEX402_numbers : eKEX402.HasNumbers := ⟨by decide, rfl, ⟨rfl, rfl, rfl⟩, by decide +kernel⟩

theorem eKEX402_valid : eKEX402.Valid where
  schedule := by decide +kernel
  rounds := by decide
  low := by decide
  high := by decide +kernel
  samples := by decide
  short := by decide +kernel
  even := rfl
  few := le_rfl
  same _ := rfl
  agrees := le_trans (by norm_num) eKEX402_numbers.agrees
  quiet := le_trans (by norm_num) eKEX402_numbers.quiet

theorem eKEX402_failure : (eKEX402.protocol.batch.pr fun B => ¬eKEX402.protocol.Accepts B) ≤ 0.0022 :=
  eKEX402_numbers.failure eKEX402_valid ⟨rfl, rfl, rfl⟩

end EkexMemory
