import AaronsonAmbainis.Concentration.Setting
import AaronsonAmbainis.Simulation.Greedy
import AaronsonAmbainis.Statements.ProductSpaces

/-!
# From concentration to approximation

At a leaf of the greedy tree, the weights of the unread coordinates are a certificate for the restricted function, and
all their expectations are small. If that makes the restricted function nearly constant, the tree can announce the constant.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset QueryTree

variable {Ω : ProductSpace} {f : Ω → ℝ} {W : Ω → Ω.Coord → ℝ} {L ξ ε δ δ' D D' : ℝ}

theorem ApproximableInMeanSquare.mono (h : ApproximableInMeanSquare f ε D) (hD : D ≤ D') :
    ApproximableInMeanSquare f ε D' :=
  h.imp fun _ h => ⟨h.1.trans hD, h.2⟩

theorem ApproximableOnMostInputs.mono (h : ApproximableOnMostInputs f ε δ D) (hδ : δ ≤ δ') (hD : D ≤ D') :
    ApproximableOnMostInputs f ε δ' D' :=
  h.imp fun _ h => ⟨fun x => (h.1 x).trans hD, h.2.1, h.2.2.trans hδ⟩

/-- `f` has a certificate of size `L` whose expected weights are at most `ξ`. -/
def HasLightCertificate (f : Ω → ℝ) (L ξ : ℝ) : Prop := ∃ W, IsCertificate f W L ∧ ∀ i, expectedWeight W i ≤ ξ

/-- The weights of the free coordinates, on the points of `C`. -/
def Subcube.weights (C : Subcube Ω) (W : Ω → Ω.Coord → ℝ) (x : Ω) (i : Ω.Coord) : ℝ :=
  if i ∈ C.free then W (C.fill x) i else 0

theorem AreWeights.restrict (h : AreWeights W L) (C : Subcube Ω) : AreWeights (C.weights W) L where
  nonneg x i := by unfold Subcube.weights; split_ifs; exacts [h.nonneg _ i, le_rfl]
  sum_le x := (h.sum_le (C.fill x)).trans' <| sum_le_sum fun i _ => by
    unfold Subcube.weights; split_ifs; exacts [le_rfl, h.nonneg _ i]

theorem Subcube.changedWeight_fill (C : Subcube Ω) (W : Ω → Ω.Coord → ℝ) (x z : Ω) :
    changedWeight (W (C.fill x)) (C.fill x) (C.fill z) = changedWeight (C.weights W x) x z :=
  sum_congr rfl fun i _ => by by_cases hi : i ∈ C.free <;> simp [weights, fill, hi]

theorem Subcube.IsLight.expectedWeight_le {C : Subcube Ω} (light : C.IsLight W ξ) (hξ : 0 ≤ ξ) (i : Ω.Coord) :
    expectedWeight (C.weights W) i ≤ ξ := by
  by_cases hi : i ∈ C.free
  · simpa [expectedWeight, weights, law, hi] using light i hi
  · simpa [expectedWeight, weights, hi] using hξ

theorem IsCertificate.at_leaf (h : IsCertificate f W L) (hξ : 0 < ξ) {C : Subcube Ω} (light : C.IsLight W ξ) :
    HasLightCertificate (fun x => f (C.fill x)) L ξ :=
  ⟨C.weights W, ⟨h.restrict C, fun x z => (h.change_le _ _).trans_eq (C.changedWeight_fill W x z)⟩,
    light.expectedWeight_le hξ.le⟩

/-- If the variance is small at every leaf, output the conditional mean. -/
theorem IsCertificate.approximable_in_mean_square (h : IsCertificate f W L) (hξ : 0 < ξ)
    (leaves : ∀ C : Subcube Ω, HasLightCertificate (fun x => f (C.fill x)) L ξ →
      Ω.law.variance (fun x => f (C.fill x)) ≤ ε) :
    ApproximableInMeanSquare f ε (L / ξ) := by
  refine ⟨(greedy W ξ (.whole Ω)).map fun C => C.law.ex f, ?_, ?_⟩
  · simpa using greedy_mean_queries_le h.toAreWeights hξ (.whole Ω)
  · simpa using greedy_error_le (error := fun C x => (f x - C.law.ex f) ^ 2)
      (fun C light => leaves C (h.at_leaf hξ light)) (.whole Ω)

/-- If the tails are thin at every leaf, output a conditional median, and give up after `k ⌈2 L / ξ⌉` queries. -/
theorem IsCertificate.approximable_on_most_inputs (h : IsCertificate f W L) (hL : 0 < L) (hξ : 0 < ξ)
    (bounded : ∀ x, f x ∈ Set.Icc 0 1) (k : ℕ)
    (leaves : ∀ (C : Subcube Ω) (m : ℝ), HasLightCertificate (fun x => f (C.fill x)) L ξ →
      IsMedian (fun x => f (C.fill x)) m → Ω.law.pr (fun x => ε < |f (C.fill x) - m|) ≤ 2 / 2 ^ k) :
    ApproximableOnMostInputs f ε (3 / 2 ^ k) (k * (2 * L / ξ + 1)) := by
  choose middle median using fun C : Subcube Ω => exists_median fun x => f (C.fill x)
  let tree := (greedy W ξ (.whole Ω)).map fun C => f (C.fill (middle C))
  have accurate : Ω.law.pr (fun x => ε < |f x - tree.eval x|) ≤ 2 / 2 ^ k := by
    simpa [tree, Law.pr_eq] using greedy_error_le (error := fun C x => if ε < |f x - f (C.fill (middle C))| then 1 else 0)
      (fun C light => (Law.pr_eq _ _).ge.trans (leaves C _ (h.at_leaf hξ light) (median C))) (.whole Ω)
  have quick : Ω.law.pr (fun x => k * ⌈2 * L / ξ⌉₊ ≤ tree.queries x) ≤ 1 / 2 ^ k := by
    simpa [tree] using greedy_queries_tail h.toAreWeights hL hξ (.whole Ω) k
  obtain ⟨g, hg⟩ := tree.exists_truncation 0 (k * ⌈2 * L / ξ⌉₊)
  refine ⟨g, fun x => (Nat.cast_le.2 (hg x).1).trans ?_, fun x => ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le k.cast_nonneg
  · rw [(hg x).2]
    split_ifs
    exacts [by simpa only [tree, eval_map] using bounded _, ⟨le_rfl, zero_le_one⟩]
  · refine (Law.pr_le_add _ fun x wrong => ?_).trans ((add_le_add accurate quick).trans_eq (by ring))
    rw [(hg x).2] at wrong
    split_ifs at wrong with stopped
    exacts [.inl wrong, .inr (not_le.1 stopped).le]

end AaronsonAmbainis
