import MerklePuzzles.Cost.Sums
import MerklePuzzles.Definitions.Problems

/-!
# Enlarging an instance of Zero-Weight Clique

Neither copies of vertices nor new parts whose edges weigh nothing change the weights that cliques can have.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles

/-- An integer that is out of range is replaced by zero. -/
def toBounded (W : ℕ) (z : ℤ) : Bounded W := ⟨if |z| ≤ W then z else 0, by split_ifs with le; exacts [le, by simp]⟩

section
variable {k n W k' n' W' : ℕ}

/-- The weight of an edge, when the vertex `u` is a copy of `u % n` and the edges at new parts weigh nothing. -/
def extendedWeight (w : Weights k n W) (p p' u v : ℕ) : ℤ :=
  if h : p < k ∧ p' < k ∧ 0 < n then
    (w ⟨p, h.1⟩ ⟨p', h.2.1⟩ ⟨u % n, Nat.mod_lt _ h.2.2⟩ ⟨v % n, Nat.mod_lt _ h.2.2⟩).val
  else 0

variable (k' n' W') in
/-- The same instance with `k'` parts of `n'` vertices. -/
def enlarge (w : Weights k n W) : Weights k' n' W' := fun p p' u v => toBounded W' (extendedWeight w p p' u v)

/-- The new parts add nothing to a sum over the pairs. -/
theorem pairSum_castLE (parts : k ≤ k') {f : Fin k' → Fin k' → ℤ}
    (zero : ∀ p p' : Fin k', ¬ (p.val < k ∧ p'.val < k) → f p p' = 0) :
    (pairSum fun p p' => f (Fin.castLE parts p) (Fin.castLE parts p')) = pairSum f := by
  have old (g : Fin k' → ℤ) (zero : ∀ p : Fin k', ¬ p.val < k → g p = 0) : ∑ p, g (Fin.castLE parts p) = ∑ p, g p :=
    Fintype.sum_of_injective (Fin.castLE parts) (Fin.castLE_injective parts) _ g
      (fun p outside => zero p fun lt => outside ⟨⟨p, lt⟩, rfl⟩) fun _ => rfl
  rw [pairSum, pairSum, ← old _ fun p new => Finset.sum_eq_zero fun p' _ => by simp [zero p p' (new ·.1)]]
  exact Finset.sum_congr rfl fun p _ => old (fun p' => if Fin.castLE parts p < p' then f _ p' else 0)
    fun p' new => by simp [zero _ p' (new ·.2)]

theorem cliqueWeight_enlarge (parts : k ≤ k') (pos : 0 < n) (weights : W ≤ W') (w : Weights k n W)
    (v : Fin k' → Fin n') : cliqueWeight (enlarge k' n' W' w) v =
      cliqueWeight w fun p => ⟨v (Fin.castLE parts p) % n, Nat.mod_lt _ pos⟩ := by
  have old (p p' : Fin k) (u u' : Fin n') : (enlarge k' n' W' w (p.castLE parts) (p'.castLE parts) u u').val =
      w p p' ⟨u % n, Nat.mod_lt _ pos⟩ ⟨u' % n, Nat.mod_lt _ pos⟩ := by
    rw [enlarge, extendedWeight, dite_eq_left ⟨p.2, p'.2, pos⟩]
    exact ite_eq_left ((Subtype.property (w _ _ _ _)).trans (Int.ofNat_le.2 weights))
  rw [cliqueWeight, ← pairSum_castLE parts fun p p' new => ?_]
  · simp only [old, cliqueWeight]
  · rw [enlarge, extendedWeight, dite_eq_right fun h => new ⟨h.1, h.2.1⟩]
    simp [toBounded]

/-- **The enlarged instance has the same answer.** -/
theorem exists_clique_enlarge (parts : k ≤ k') (pos : 0 < n) (vertices : n ≤ n') (weights : W ≤ W')
    (w : Weights k n W) : (∃ v, cliqueWeight (enlarge k' n' W' w) v = 0) ↔ ∃ v, cliqueWeight w v = 0 := by
  simp only [cliqueWeight_enlarge parts pos weights]
  refine ⟨fun ⟨_, zero⟩ => ⟨_, zero⟩, fun ⟨v, zero⟩ => ?_⟩
  refine ⟨fun p => Fin.castLE vertices (if lt : p.val < k then v ⟨p, lt⟩ else ⟨0, pos⟩), .trans ?_ zero⟩
  exact congrArg _ (funext fun p => Fin.ext (by simp [Nat.mod_eq_of_lt]))

end

/-! ## The cost -/

variable [Scale] [Model] (k n W : ℕ → ℕ) [Param k] [Param n]

theorem local_extendedWeight : Local fun N (x : Weights (k N) (n N) (W N) × ℕ × ℕ × ℕ × ℕ) =>
    extendedWeight x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold extendedWeight
  locality

theorem local_enlarge (k' n' W' : ℕ → ℕ) [Param k'] [Param n'] [Param W'] :
    Local fun N (w : Weights (k N) (n N) (W N)) => enlarge (k' N) (n' N) (W' N) w := by
  have := local_extendedWeight k n W
  have : Local fun N (z : ℤ) => toBounded (W' N) z :=
    Local.recode (f := fun N (z : ℤ) => if |z| ≤ W' N then z else 0) (by locality) fun _ _ => rfl
  unfold enlarge
  locality

end MaxCutOneWay
