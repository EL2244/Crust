import StatisticalDifference.Oracle.EntropySums
import Shared.Cryptography.ZeroKnowledge.Hardness

/-!
# From a zero-knowledge proof to an entropy gap, with an oracle

The reduction of Goldreich and Vadhan uses the verifier and the simulator only as black boxes. The library gives every
distribution of views a `score`, which is a sum of entropies. The simulator scores at most 1/2 on no-instances, and nearly 2/3 or
more on long yes-instances. These facts do not mention computation, so what is left here is to see that the score can be sampled
with the oracle.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Real Shared

variable {ι ι' : Type} {e : ι → Tree} {e' : ι' → Tree} {O : Oracle} {V : ι → Verifier}

/-- The code `e a` shows the sizes of the verifier `V a`, and its steps can be computed with the oracle. -/
structure Runnable (e : ι → Tree) (V : ι → Verifier) (O : Oracle) : Prop where
  sizes : PTime e fun a => ((V a).coins, (V a).rounds, (V a).questionLength, (V a).answerLength)
  ask : OTime (ext e fun a => (V a).View) (fun p => (V p.1).ask p.2) fun _ => O
  accepts : OTime (ext e fun a => (V a).View) (fun p => (V p.1).accepts p.2) fun _ => O

namespace Runnable
variable (hV : Runnable e V O)
include hV

theorem pull (u : ι' → ι) (hu : PTree e' fun a => e (u a)) : Runnable e' (fun a => V (u a)) O :=
  have view := hu.ext_map fun a => (V a).View
  ⟨hV.sizes.pull u hu, hV.ask.pull (fun p : Σ a, (V (u a)).View => ⟨u p.1, p.2⟩) view,
    hV.accepts.pull (fun p : Σ a, (V (u a)).View => ⟨u p.1, p.2⟩) view⟩

/-- The verifier can be run again on the coins and the answers of a view. -/
theorem otime_replay {v : ∀ a, (V a).View} {n : ι → ℕ} (hv : PTime e v) (hn : PTime e n) :
    OTime e (fun a => (V a).replay (v a) (n a)) fun _ => O := by
  have question : PTime e fun a => (V a).questionLength := hV.sizes.snd.snd.fst
  have answer : PTime e fun a => (V a).answerLength := hV.sizes.snd.snd.snd
  have short : Bounded e fun a => {t : (V a).Conversation // t.length ≤ n a} := Bounded.list (by ptime) hn.pbound
  obtain ⟨b, hb, le⟩ := (PSpace.cube hV.sizes.fst).bounded.prod short
  refine OTime.recurrence_of_small (σ := fun a => (V a).replay (v a)) (fun a i w => (V a).extend w ((V a).answer (v a) i))
    (fun _ _ _ => rfl) hn (hv.fst.pair .nil) ?_ hb
    fun a i hi => le a (((V a).replay (v a) i).1, ⟨((V a).replay (v a) i).2, by simpa using hi⟩)
  exact (hV.pull (e' := ext e fun _ => ℕ) Sigma.fst ptree_ext).ask.apply
    (fun p question => (p.2.1, p.2.2 ++ [(question, (V p.1.1).answer (v p.1.1) p.1.2)])) (by unfold Verifier.answer; ptime)

theorem osample_replay {S : ∀ a, Law (V a).View} {n : ι → ℕ} (hS : OSample e S fun _ => O) (hn : PTime e n) :
    OSample e (fun a => (S a).map ((V a).replay · (n a))) fun _ => O :=
  hS.map_otime _ ((hV.pull (e' := ext e fun a => (V a).View) Sigma.fst ptree_ext).otime_replay .var hn.weaken)

/-- The score of the simulator is a sum of entropies. -/
theorem oentropy_score {S : ∀ a, Law (V a).View} (hS : OSample e S fun _ => O) :
    OEntropy e (fun a => (V a).score (S a)) fun _ => O := by
  have rounds : PTime e fun a => (V a).rounds := hV.sizes.snd.fst
  have last := hV.osample_replay hS rounds
  have accepted := OEntropy.pr (last.map_otime (fun a => (V a).accepts) hV.accepts)
  have spent : OEntropy e (fun a => ∑ i : Fin (V a).rounds, (V a).spent ((S a).map ((V a).replay · i))) fun _ => O :=
    have inRound := hV.pull (e' := ext e fun a => Fin (V a).rounds) Sigma.fst ptree_ext
    .sum (.fin rounds) (.condEntropy (inRound.osample_replay (n := fun p => p.2.val) (hS.pull Sigma.fst ptree_ext) (by ptime))
      (fun p => (V p.1).ask) (fun _ => Prod.snd) inRound.ask PTime.var.snd)
  have hidden := OEntropy.condEntropy last (fun _ => Prod.fst) (fun _ => Prod.snd) PTime.var.fst.oTime PTime.var.snd
  refine (accepted.sub (((OEntropy.of_pentropy (.natCast hV.sizes.fst)).sub spent).sub hidden)).congr fun a => ?_
  rw [Verifier.score, Verifier.missing, ← Fin.sum_univ_eq_sum_range]
  rfl

end Runnable

variable [Coded ι] {A : PromiseProblem ι}

namespace IsEfficientWith
variable (hV : IsEfficientWith O V)
include hV

theorem oentropy_score {S : ∀ x, Law (V x).View} (hS : SamplableWith O S) :
    OEntropy enc (fun x => (V x).score (S x)) fun _ => O := by
  let code (x : ι) : Tree := enc (x, (V x).coins, (V x).rounds, (V x).questionLength, (V x).answerLength)
  have known : PTree code fun x => enc x := PTree.self.fst
  have view := known.ext_map (φ := id) fun x => (V x).View
  have runnable : Runnable code V O :=
    ⟨PTree.self.snd, (computedWith_iff.1 hV.ask).pull id view, (computedWith_iff.1 hV.accepts).pull id view⟩
  exact (runnable.oentropy_score ((samplableWith_iff.1 hS).pull id known)).of_oracle_code
    (OTree.keep (computedWith_iff.1 hV.sizes))

/-- On long instances, a negligible change in the distribution hardly changes the score. -/
theorem score_le_of_negligible {ε : ℕ → ℝ} (hε : Negligible ε) :
    ∃ n₀, ∀ x, n₀ ≤ codeLength x → ∀ μ ν, Close (ε (codeLength x)) μ ν → (V x).score μ ≤ (V x).score ν + 1 / 12 := by
  obtain ⟨c, le⟩ : PBound enc fun x => (V x).sensitivity :=
    (PTime.pbound (e := enc) (n := fun s : ℕ × ℕ × ℕ × ℕ => s.2.1 * (s.2.2.1 + 3) + (s.1 + 3) + 1) (by ptime)).pull_of_size
      (fun x => ((V x).coins, (V x).rounds, (V x).questionLength, (V x).answerLength)) (computedWith_iff.1 hV.sizes).size
  obtain ⟨n₀, small⟩ := Filter.eventually_atTop.1
    ((hε.poly_mul (m := fun n => (12 * (n + 1) ^ c) ^ 2) (by fun_prop)).abs_le_inv_pow 0)
  refine ⟨n₀, fun x long μ ν close => ?_⟩
  have one : (1 : ℝ) ≤ (V x).sensitivity := by exact_mod_cast Nat.le_add_left 1 _
  have bound : ((V x).sensitivity : ℝ) ≤ (codeLength x + 1) ^ c := by rw [codeLength_eq]; exact_mod_cast le x
  have tiny : (12 * (V x).sensitivity : ℝ) ^ 2 * ε (codeLength x) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ close.nonneg) (((le_abs_self _).trans (small _ long)).trans (by simp))
    push_cast
    gcongr
  have root : 12 * (V x).sensitivity * √(ε (codeLength x)) ≤ 1 := by
    rwa [← sqrt_le_one, sqrt_mul (by positivity), sqrt_sq (by positivity)] at tiny
  have large : 2 ≤ (12 * (V x).sensitivity : ℝ) ^ 2 := by linarith [one_le_pow₀ (n := 2) one]
  linarith [(V x).score_le_of_close close (by linarith [mul_le_mul_of_nonneg_right large close.nonneg])]

end IsEfficientWith

/-- Relative to `O`, the problem reduces to Entropy Difference. -/
def HasEntropyGap (O : Oracle) (A : PromiseProblem ι) : Prop :=
  ∃ q : ι → ℝ, (OEntropy enc q fun _ => O) ∧ (∀ x ∈ A.yes, 1 ≤ q x) ∧ ∀ x ∈ A.no, q x ≤ -1

/-- The answers to the finitely many short instances can be looked up. -/
theorem HasEntropyGap.of_long {q : ι → ℝ} (h : OEntropy enc q fun _ => O) (n₀ : ℕ)
    (yes : ∀ x ∈ A.yes, n₀ ≤ codeLength x → 1 ≤ q x) (no : ∀ x ∈ A.no, q x ≤ -1) : HasEntropyGap O A := by
  classical
  have finite : {x : ι | codeLength x < n₀}.Finite := (List.finite_length_lt Bool n₀).preimage encode_injective.injOn
  obtain ⟨table, mem⟩ : ∃ table : List ι, ∀ x, x ∈ table ↔ codeLength x < n₀ ∧ x ∈ A.yes :=
    ⟨sorted (finite.toFinset.filter (· ∈ A.yes)), by simp⟩
  refine ⟨_, .ite (c := (· ∈ table)) (.memList .self (.const table)) (.of_pentropy (.intCast 1)) h,
    fun x hx => ?_, fun x hx => ?_⟩
  · split_ifs with listed
    exacts [Int.cast_one.ge, yes x hx (not_lt.1 fun short => listed ((mem x).2 ⟨short, hx⟩))]
  · exact (ite_eq_right fun listed => A.disjoint x ((mem x).1 listed).2 hx).trans_le (no x hx)

/-- Every problem in `SZK^O` reduces to Entropy Difference relative to `O`. -/
theorem InSZKWith.hasEntropyGap (h : InSZKWith O A) : HasEntropyGap O A := by
  obtain ⟨V, P, S, ε, hV, hS, hε, complete, sound, close⟩ := h
  obtain ⟨n₀, stable⟩ := hV.score_le_of_negligible hε
  -- The score is at least 7/12 or at most 1/2, so `24 * score - 13` is at least 1 or at most -1.
  refine .of_long (((hV.oentropy_score hS).nat_mul (.const 24)).sub (.of_pentropy (.intCast 13))) n₀ (fun x yes long => ?_)
    fun x no => ?_ <;> push_cast
  · linarith [stable x long _ _ (statDist_le_iff.1 (close x yes)).symm, (V x).score_view (P x), complete x yes]
  · linarith [((V x).score_le (S x)).trans (logb_one_add_le_half (Law.pr_nonneg _ _) (sound x no _))]

end StatisticalDifference
