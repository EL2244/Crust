import LossyFunctions.Search.UniformOutputs

/-!
# Two-to-one circuits

Line (b) of Theorem 11.1, which concerns Shmueli and Zhandry's candidate. The attacker finds collisions of the planted
instance as often as those of the real program, and every one of them solves the instance.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

/-- A circuit that loses one output bit, extended with bits that it copies. -/
theorem extends_splice_tail {a m v : ℕ} (f : Str a → Str m) (shape : a = m + 1) (le : m ≤ v) :
    Extends (fun w : Str (v + 1) => splice (a - 1) (fit v (f (fit a w))) (Fin.tail w)) f (v + 1) := by
  subst shape
  refine fun w w' => (splice_eq_iff le).trans (and_congr_right fun _ => ⟨fun h => ?_, fun h j ge => ?_⟩)
  · exact Fin.cases (fun ge => absurd ge (by simp)) fun j ge _ => h j (Nat.le_of_succ_le_succ ge)
  · exact h j.succ (Nat.succ_le_succ ge) j.succ.2

variable [Regime] [Attackers] [HasGenerator] {u n k : Scale} {P : PermutableFamily}

/-- **Line (b).** If collisions of two-to-one circuits are hard to find in the worst case, then so are those of a
permutation with its last bit deleted. -/
theorem droppingLastBit_vanishes (un : u ≪ n) (nk : n ≪ k) (hP : P.Hides)
    (hard : NoAttackerSolves u fun s (f : AnyCircuit) y => Regular 2 f.run ∧ f.1 = f.2.1 + 1 → IsCollision s f y)
    {A : ∀ i, (Str (n i) → Str (n i - 1)) → Law (Str (n i) × Str (n i))} (hA : Finder k A) :
    Vanishes fun i => (unif _).ex fun K => success (A i) (droppingLastBit P (n i) (k i) K) := by
  obtain ⟨ℓ, uℓ, ℓn⟩ := un.exists_between
  obtain ⟨v, hv, rows⟩ : ∃ v, Poly n v ∧ ∀* i, n i = ℓ i + (v i + 1) ∧ u i ≤ v i :=
    ⟨fun i => n i - ℓ i - 1, by small,
      (Poly.le (f := fun i => ℓ i + u i + 1) (by small) ℓn).mono fun _ _ => by dsimp only; omega⟩
  have hπ := hP.isPermutable (m := fun i => n i) nk (by small)
  obtain ⟨inputs, U, hinputs, hU, spec⟩ :=
    exists_evaluator (fun f => f) (by ptime) un.le (fun i => v i + 1) v (by small) hv
  let extended (i a) (w : Str (v i + 1)) := splice (inputs i a - 1) (U i a w) (Fin.tail w)
  obtain ⟨f, hf, fails⟩ := (hA.onInputs hπ (by small)).exists_failure hard checkable_isCollision
    (fun i p => hat (n i) (ℓ i) (n i - 1) (extended i p.1)) (fun i => answer (ℓ i) (v i + 1) (u i))
    (by dsimp only [extended]; small) (by small)
  let planted (i) := extended i (input (u i) (f i))
  have extension : ∀* i, Extends (planted i) (f i).run (v i + 1) := by
    filter_upwards [hf, rows] with i ⟨⟨_, shape⟩, short⟩ rows
    simpa only [planted, extended, spec i _ short] using extends_splice_tail _ shape ((arities_le short).2.trans rows.2)
  -- Every collision of the planted table solves the instance.
  have rare : Vanishes fun i => success (onInputs (fun i => P.perm (k i) (n i)) A i) (hat _ (ℓ i) _ (planted i)) := by
    refine (fails fun _ => 0).mono ?_
    filter_upwards [hf, rows, extension] with i hf rows extension x h
    obtain ⟨differ, same⟩ := h.of_hat rows.1 (by omega)
    exact isCollision_answer hf.2 (extension.collides same (by simpa using differ))
  -- And that table passes for the real one.
  have passes := near_of_same_law (Observer.mono (hπ.observer_inputs hA.observer) nk.le)
    (hπ.blindToSwaps nk.le hA.observer) uℓ ℓn (by small) planted (fun i => truncation (v i))
    (by dsimp only [planted, extended]; small) (by small) (by
      filter_upwards [hf, rows, extension] with i ⟨⟨regular, _⟩, short⟩ rows extension
      have := arities_le short
      exact ⟨rows.1, (law_of_regular (regular.extend (by omega) le_rfl extension) (by simp [pow_succ])).trans
        (law_of_regular (regular_truncation (Nat.le_succ _) le_rfl) (by simp [pow_succ])).symm⟩)
  simp only [success_onInputs] at rare
  refine (rare.of_near passes).congr (rows.mono fun i rows => ?_)
  rw [hat_truncation rows.1 le_rfl, show ℓ i + v i = n i - 1 by omega]
  simp only [permuteInputs, truncation, fit_self, ex_unif_pair]
  exact Law.ex_congr _ fun _ => (Law.ex_const _ _).symm

end LossyFunctions.Search
