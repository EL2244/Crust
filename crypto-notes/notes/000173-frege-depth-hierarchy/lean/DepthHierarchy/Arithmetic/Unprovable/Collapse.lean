import DepthHierarchy.Arithmetic.Unprovable.Answers
import DepthHierarchy.Evaluation
import DepthHierarchy.Switching
/-!
# Each lift removes a quantifier

The requests of a proof concern only quasipolynomially many gates. So undoing the `d` lifts turns the gates of levels `1` to `d` into
shallow decision trees in the variables of the ordering principle. This is Step 2 of the proof of Theorem 17.5.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open ProofSystems Complexity
variable {ℓ s : ℕ}

open Classical in
/-- The gates that the requests `F` concern, above the trees `A` that compute the bits of the oracle. -/
noncomputable def layers {V : Type} (ℓ : ℕ) (F : Finset Name) (A : ℕ → DecisionTree V Bool) : Layers V Gate where
  level := Gate.level
  input
    | .bit x => A x
    | .fails _ _ => .leaf false
  Fires := Gate.Fires ℓ
  layered
    | .bit _, _, _, _, _, h => h
    | .fails _ _, _, _, _, sub, h => Forces.mono h fun l hl => sub l (Nat.lt_succ_of_le hl)
  gates := F.biUnion (Name.gates ℓ)

theorem mem_layers_gates {V : Type} {F : Finset Name} {A : ℕ → DecisionTree V Bool} {x g} (hx : x ∈ F) (hg : g ∈ x.gates ℓ) :
    g ∈ (layers ℓ F A).gates := by
  classical exact Finset.mem_biUnion.2 ⟨x, hx, hg⟩

/-- A request concerns few gates, and they are narrow. -/
theorem Name.gates_few_narrow {a : Name} (small : a.size ≤ s) :
    (a.gates ℓ).card ≤ 2 ^ (ℓ * s) ∧ ∀ g ∈ a.gates ℓ, Narrow ((ℓ + 2) ^ s) (g.Fires ℓ) := by
  classical
  rcases a with _ | @⟨n, r, v⟩
  · simp [Name.gates]
  cases r with
  | gate φ =>
    simp only [Name.size, Request.effort] at small
    simp only [Name.gates, Request.gates]
    refine ⟨Finset.card_image_le.trans ?_, fun g hg => ?_⟩
    · rw [Fintype.card_piFinset_const, Finset.card_range, Nat.pow_mul]
      exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
      exact (narrow_forces ℓ φ u false).mono (Nat.pow_le_pow_right (by omega) (by omega))
  | _ => simp [Name.gates, Request.gates]

/-- If `a` is large compared with a bound `X` on all the other numbers, the gates become trees of height `16 X`. -/
theorem exists_evaluation {d a X : ℕ} {F : Finset Name} (A : ℕ → DecisionTree (eta d a).Var Bool) (small : ∀ x ∈ F, x.size ≤ s)
    (shallow : ∀ v, (A v).depth ≤ X) (hF : F.card ≤ X) (hℓ : ℓ * s ≤ X) (hw : (ℓ + 2) ^ s ≤ X) (ha : 2 ^ 18 * X ^ 3 ≤ a) :
    Nonempty (Evaluation (layers ℓ F A) (eta d a).toCNF (OP a).toCNF d (16 * X)) := by
  classical
  have pos : 0 < X := (Nat.pow_pos (by omega)).trans_le hw
  have few : (layers ℓ F A).gates.card ≤ X * 2 ^ X :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun x hx => (Name.gates_few_narrow (small x hx)).1).trans
      (Nat.mul_le_mul hF (Nat.pow_le_pow_right (by omega) hℓ))
  have narrow : ∀ g ∈ (layers ℓ F A).gates, Narrow X (g.Fires ℓ) := fun g hg =>
    let ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
    ((Name.gates_few_narrow (small x hx)).2 g hg).mono hw
  have switch (τ : ThreeCNF) : Switches (lift a a τ).toCNF τ.toCNF (X * 2 ^ X) (X * (16 * X)) (16 * X) := by
    have square : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right pos (by omega)
    refine switches_many_shares τ (Nat.mul_pos pos (by omega)) (by omega) (by linarith) (by linarith [Nat.zero_le (X ^ 3)]) ?_
    calc X * 2 ^ X * (X * (16 * X) * (16 * X)) = 2 ^ 8 * 2 ^ X * X ^ 4 := by ring
      _ ≤ 2 ^ 8 * 2 ^ X * (2 ^ X) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4)
      _ = 2 ^ (8 + X + X * 4) := by rw [Nat.pow_add 2 (8 + X), Nat.pow_add 2 8, Nat.pow_mul]
      _ < 2 ^ (16 * X) := Nat.pow_lt_pow_right (by omega) (by omega)
  have start : Evaluation (layers ℓ F A) (eta d a).toCNF (eta d a).toCNF 0 (16 * X) :=
    .initial (.rename id) (fun π hπ => hπ.subset fun l hl => by simpa using hl) fun
      | .bit x => (shallow x).trans (by omega)
      | .fails _ _ => Nat.zero_le _
  simpa only [Nat.zero_add] using Evaluation.descend (τ := OP a) few narrow switch d start

end DepthHierarchy.Arithmetic.Unprovable
