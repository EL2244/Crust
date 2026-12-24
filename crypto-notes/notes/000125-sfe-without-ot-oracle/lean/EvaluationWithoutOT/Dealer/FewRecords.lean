import EvaluationWithoutOT.Dealer.Replay
import EvaluationWithoutOT.Background.Values

/-!
# Given the execution, a record has polynomially many bits

This is needed to recycle the leaks. Once the cells that are not hidden are fixed, each sight is determined by the
decisions of the referees of the few sessions that Eve has touched.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset

/-- A plan of size `N` has `N² + 1` sights, each with `N` decisions in each of `N²` sessions. -/
def recordBits (N : ℕ) : ℕ := N * N * N * (N * N + 1)

namespace Setting
variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg : Type} {N g : ℕ} (X : Setting Δ μ Msg N g)

theorem few_sights (O₀ : Tables Addr) {M : List Mark} (few : M.length ≤ N * N) (small : ∀ m ∈ M, m.item.Small X.s N) :
    FewValues (X.sight (fun H => (Δ H.κ).speaks) · M) {O | X.Alike O₀ O} (2 ^ (N * N * N)) := by
  classical
  obtain ⟨headers, card, all⟩ := ((few_touched M).of_le few).exists_finset
  let decisions (O : Tables Addr) := (headers ×ˢ range N).filter fun c =>
    ∃ sk, resolve (services Δ) O c.1 = some sk ∧ c.2 ∈ (Δ c.1.κ).speaks (session O c.1.κ sk)
  refine FewValues.of_determined (key := decisions) ((Few.finset (headers ×ˢ range N).powerset).mono ?_ ?_)
    fun O hO O' hO' same => ?_
  · rintro _ ⟨O, -, rfl⟩
    exact mem_powerset.2 (filter_subset ..)
  · rw [card_powerset, card_product, card_range]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right N card)
  have alike : X.Alike O O' := (Set.EqOn.symm hO).trans hO'
  refine alike.sight_eq small fun H sk touched live => Finset.ext fun m => ?_
  by_cases step : m < 2 * (Δ H.κ).W
  · have lt : m < N := by have := (Δ H.κ).W_le_length.trans (X.length_le _ live.small); omega
    have mem : H ∈ headers := all.subset touched
    simpa [decisions, mem, lt, ← alike.resolve_eq, live.resolves] using congrArg ((H, m) ∈ ·) same
  · simp only [speaks, mem_decisions, step, false_and]

theorem card_target (O₀ : Tables Addr) {l : List Msg} (short : l.length ≤ N) :
    (X.target O₀ l).support.card ≤ 2 ^ recordBits N := by
  have le := Nat.mul_le_mul_right N short
  obtain ⟨A, within, run⟩ := (X.bounded.queryable l).of_le (Nat.succ_le_succ le)
  obtain ⟨records, card, all⟩ := Few.exists_finset <| FewValues.run within (O := X.sight fun H => (Δ H.κ).speaks)
    fun M hM => X.few_sights O₀ (hM.1.trans le) hM.2
  refine le_trans (card_le_card fun σ h => ?_) card
  obtain ⟨O, hO, rfl⟩ := Law.mem_support_map.1 h
  exact all.subset ⟨O, alike_of_mem hO, run _⟩

end Setting
end EvaluationWithoutOT.Dealer
