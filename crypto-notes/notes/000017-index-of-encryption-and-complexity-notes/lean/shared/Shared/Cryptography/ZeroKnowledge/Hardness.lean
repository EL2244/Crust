import Shared.Cryptography.Efficient
import Shared.Cryptography.ZeroKnowledge.EntropySums
import Shared.Cryptography.ZeroKnowledge.Score

/-! # Every problem in SZK reduces to Entropy Difference

As Goldreich and Vadhan observed, the score of the simulator is a sum of entropies. It is at most 1/2 on no-instances, and close
to 2/3 or above on long yes-instances. -/

noncomputable section
namespace Cryptography
open Complexity Real Shared

variable {α : Type} [Coded α] {V : α → Verifier}

namespace Verifier.IsEfficient
variable (hV : IsEfficient V) {γ : Type} {e : γ → Tree} {x : γ → α} {n : γ → ℕ}
include hV

theorem ptime_replay {v : ∀ c, (V (x c)).View} (hx : PTime e x) (hv : PTime e v) (hn : PTime e n) :
    PTime e fun c => (V (x c)).replay (v c) (n c) := by
  have coins := hV.coins.ptime.pull x hx
  have question := hV.questionLength.ptime.pull x hx
  have answer := hV.answerLength.ptime.pull x hx
  have ask : PTime (ext e fun c => (V (x c)).View) fun p => (V (x p.1)).ask p.2 := hV.ask.call hx.weaken .var
  have short : Bounded e fun c => {t : (V (x c)).Conversation // t.length ≤ n c} := Bounded.list (by ptime) hn.pbound
  obtain ⟨b, hb, le⟩ := (PSpace.cube coins).bounded.prod short
  refine PTime.recurrence_of_small (σ := fun c => (V (x c)).replay (v c))
    (f := fun c i w => (V (x c)).extend w ((V (x c)).answer (v c) i)) (fun _ _ _ => rfl) hn (hv.fst.pair .nil) ?_ hb
    fun c i hi => le c (((V (x c)).replay (v c) i).1, ⟨((V (x c)).replay (v c) i).2, by simpa using hi⟩)
  unfold Verifier.extend Verifier.answer
  ptime

/-- The score of a samplable law is a sum of entropies. -/
theorem pentropy_score {S : ∀ x, Law (V x).View} (hS : Samplable S) : PEntropy enc fun x => (V x).score (S x) := by
  have replayed {γ : Type} {e : γ → Tree} {x : γ → α} {n : γ → ℕ} (hx : PTime e x) (hn : PTime e n) :
      PSample e fun c => (S (x c)).map ((V (x c)).replay · (n c)) :=
    (hS.call hx).map (hV.ptime_replay hx.weaken .var hn.weaken)
  have self := PTime.self (α := α)
  have last := replayed self hV.rounds.ptime
  have accepted : PEntropy enc fun x => ((S x).map ((V x).replay · (V x).rounds)).pr fun v => (V x).accepts v :=
    .pr last (.eq (hV.accepts.call self.weaken .var) (.const true))
  have spent : PEntropy (ext enc fun _ : α => ℕ) fun p => (V p.1).spent ((S p.1).map ((V p.1).replay · p.2)) :=
    .condEntropy (f := fun p : Σ _ : α, ℕ => (V p.1).ask) (g := fun _ => Prod.snd) (replayed self.weaken .var)
      (hV.ask.call self.weaken.weaken .var) PTime.var.snd
  have hidden : PEntropy enc fun x => (V x).hidden ((S x).map ((V x).replay · (V x).rounds)) :=
    .condEntropy (f := fun _ => Prod.fst) (g := fun _ => Prod.snd) last PTime.var.fst PTime.var.snd
  exact accepted.sub (((PEntropy.natCast hV.coins.ptime).sub
    (.sum_range (q := fun x i => (V x).spent ((S x).map ((V x).replay · i))) hV.rounds.ptime spent)).sub hidden)

/-- On long instances, a negligible change in the law hardly changes the score. -/
theorem score_le_of_negligible {ε : ℕ → ℝ} (hε : Negligible ε) :
    ∃ n₀, ∀ x, n₀ ≤ codeLength x → ∀ μ ν, Close (ε (codeLength x)) μ ν → (V x).score μ ≤ (V x).score ν + 1 / 12 := by
  obtain ⟨c, le⟩ : PBound enc fun x => (V x).sensitivity := by
    have coins := hV.coins.ptime
    have rounds := hV.rounds.ptime
    have question := hV.questionLength.ptime
    exact PTime.pbound (by unfold sensitivity; ptime)
  obtain ⟨n₀, small⟩ := Filter.eventually_atTop.1
    ((hε.poly_mul (m := fun n => (12 * (n + 1) ^ c) ^ 2)
      (((PolyBounded.const 12).mul (PolyBounded.id.succ.pow c)).pow 2)).abs_le_inv_pow 0)
  refine ⟨n₀, fun x long μ ν close => ?_⟩
  have one : (1 : ℝ) ≤ (V x).sensitivity := by exact_mod_cast Nat.le_add_left 1 _
  have bound : ((V x).sensitivity : ℝ) ≤ (codeLength x + 1) ^ c := by rw [codeLength_eq]; exact_mod_cast le x
  have tiny : (12 * (V x).sensitivity : ℝ) ^ 2 * ε (codeLength x) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ close.nonneg) (((le_abs_self _).trans (small _ long)).trans (by simp))
    push_cast
    gcongr
  have root : 12 * (V x).sensitivity * √(ε (codeLength x)) ≤ 1 := by
    rwa [← sqrt_le_one, sqrt_mul (by positivity), sqrt_sq (by positivity)] at tiny
  have large : 2 ≤ (12 * (V x).sensitivity : ℝ) ^ 2 := by nlinarith
  linarith [(V x).score_le_of_close close (by linarith [mul_le_mul_of_nonneg_right large close.nonneg])]

end Verifier.IsEfficient

theorem logb_one_add_le_half {s : ℝ} (nonneg : 0 ≤ s) (le : s ≤ 1 / 3) : logb 2 (1 + s) ≤ 1 / 2 := by
  have square : logb 2 ((1 + s) ^ 2) ≤ logb 2 2 := logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)
  rw [logb_pow, logb_self_eq_one one_lt_two] at square
  push_cast at square
  linarith

/-- **Entropy Difference is hard for SZK.** -/
theorem _root_.Complexity.PromiseProblem.InSZK.reducesTo_entropyDifference {A : PromiseProblem α} (h : A.InSZK) :
    A.ReducesTo entropyDifference := by
  obtain ⟨V, P, proof, S, ε, hS, hε, close⟩ := h
  obtain ⟨n₀, stable⟩ := proof.efficient.score_le_of_negligible hε
  refine (proof.efficient.pentropy_score hS).reducesTo_of_long (low := 1 / 2) (high := 7 / 12) (by norm_num) n₀
    (fun x yes long => ?_) fun x no _ => ?_
  · linarith [stable x long _ _ (statDist_le_iff.1 (close x yes)).symm, (V x).score_view (P x), proof.complete x yes]
  · exact ((V x).score_le (S x)).trans (logb_one_add_le_half (Law.pr_nonneg _ _) (proof.sound x no _))

end Cryptography
