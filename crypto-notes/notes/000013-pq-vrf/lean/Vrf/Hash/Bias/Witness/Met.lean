import Vrf.Hash.Bias.Witness.Main
/-! # Premises that hold together -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- In the chain tree the steps and the parents are plain points, and the outputs are not. An honest proof opens its position. -/
theorem plain (X Msg : Type) (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) : (∀ x, (chainPaths e s).Plain (e (.step x))) ∧
    (∀ l r, (chainPaths e s).Plain (e (.parent l r))) ∧
    (∀ pk (p : s.Pos) x m, ¬ (chainPaths e s).Plain (e (.output pk (ix p.1) (ix (p.2 + 1)) x m))) ∧
    ∀ H seed p m, ∃ x T, (chainPaths e s).Opens H (ChainTree.key (M := Id) (H ∘ e) s seed, p, m) x T := by
  refine ⟨fun x => ?_, fun l r => ?_, fun pk p x m h => h ⟨((pk, p, m), .inr x), rfl⟩, fun H seed p m => ?_⟩
  iterate 2 rintro ⟨⟨a, ⟨⟨⟩⟩ | s⟩, k⟩; cases e.injective k
  let π := ChainTree.prove (M := Id) (H ∘ e) s seed p; let pk := ChainTree.key (M := Id) (H ∘ e) s seed
  have r := ChainTree.sim_opens (logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) s pk p π
  have v : (ChainTree.opens (noted (H ∘ e)) s pk p π).1 = true :=
    (ChainTree.sim_opens (Sim.value _) (H := noted (H ∘ e)) (H' := H ∘ e) (fun _ => rfl) s pk p π).trans (ChainTree.opens_prove ..)
  exact ⟨π.1, _, π.2, (show run H _ = _ from r).trans (by rw [v])⟩
/-- 1,024 chains of length 1,024, on messages of 32 bytes. -/
def trees : ChainTree.Shape := ⟨10, 1024, by norm_num, by norm_num⟩
abbrev In := trees.Pos × Node
abbrev same : Point Node Node Node ↪ Point Node Node Node := .refl _
abbrev paths := chainPaths same trees
def first : trees.Pos := (0, ⟨0, by decide⟩)
/-- The verifier of one proof, which gives its output under the label l. -/
def check {Lab : Type} (l : Lab) (pk : Node) (i : In) (π : ChainTree.Proof) : Program (Point Node Node Node) Node (List (Lab × Node)) :=
  (fun y => (y.map (l, ·)).toList) <$> (ChainTree.scheme same trees).verify pk i π
/-- A beacon is the message at the first position of the registered key. -/
def place (f : Node × Node) (_ : Unit) : Option (Node × In) := some (f.1, first, f.2)
theorem checks (pk i π) : paths.Checks 1035 (fun _ : Unit => some (pk, i))
    ((fun y => (y.map ((), ·)).toList) <$> (ChainTree.scheme same trees).verify pk i π) := by
  unfold paths chainPaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (chain_plain ..)
theorem point (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [pr_eq_value, card_node]
theorem wanted {A : Type} [Fintype A] {_ : DecidableEq A} (a : A) (y : Node) : pr (unif (A → Node)) (Meets (· = [(a, y)])) ≤ 1 / 2 ^ 256 :=
  (pr_mono _ (E' := fun f => f a = y) (by rintro f ⟨_, rfl, h⟩; exact h _ (.head _))).trans ((pr_point a (· = y)).trans_le (point y).le)
/-- For each type of inputs, one wanted output meets the premises of `Lists` and of `Accounts` at ε = 2^-256. -/
theorem wants (A : Type) [Fintype A] {_ : DecidableEq A} (a : A) (y : Node) (t : ℕ) :
    (¬ ([] : List (A × Node)) = [(a, y)] ∧ pr (unif (A → Node)) (Meets (· = [(a, y)])) ≤ 1 / 2 ^ 256) ∧
    pr (unif ((Fin t → Node) × (A → Node))) (fun u => Meets (· = [(a, y)]) u.2) ≤ 1 / 2 ^ 256 :=
  ⟨⟨nofun, wanted ..⟩, (pr_le_iff (by positivity)).2 ((mean_unif_prod fun u : _ × (A → Node) => ind (Meets (· = [(a, y)]) u.2)).trans_le
    (mean_le _ fun _ _ => (pr_le_iff (by positivity)).1 (wanted a y)))⟩
/-- This chain tree meets the premises of `AnyKey`, for one wanted output of chance 2^-256, and those of `Late`, for a beacon of 256 bits. -/
theorem together : paths.Ok (2 / 2 ^ 256) ∧
    ((∀ σ : Node × In × ChainTree.Proof, paths.Checks 1035 some (check (σ.1, σ.2.1) σ.1 σ.2.1 σ.2.2)) ∧
      ∀ pk : Node, ¬ ([] : List (In × Node)) = [((first, 0), pk)] ∧
        pr (unif (In → Node)) (Meets (· = [((first, 0), pk)])) ≤ 1 / 2 ^ 256) ∧
    (∀ f π, paths.Checks 1035 (place f) (check () f.1 (first, f.2) π)) ∧ (∀ f l l' u, u ∈ place f l → u ∈ place f l' → l = l') ∧
    (∀ k, ∃ keys : Finset Node, keys.card ≤ 1 ∧ ∀ b l, ∀ u ∈ place (k, b) l, u.1 ∈ keys) ∧
    ∀ k u, pr (unif Node) (fun b => ∃ l, u ∈ place (k, b) l) ≤ 1 / 2 ^ 256 := by
  exact ⟨chainPaths_ok .., ⟨fun σ => checks_one checks rfl _, fun pk => ⟨(List.cons_ne_nil _ _).symm, wanted ..⟩⟩, fun f π => checks_one (place := place f) (l := ()) checks rfl _,
    fun _ _ _ _ _ _ => rfl, fun k => ⟨{k}, by simp, by rintro _ _ _ ⟨⟩; simp⟩,
    fun k u => (pr_mono _ (by rintro b ⟨_, ⟨⟩⟩; rfl)).trans (point u.2.2).le⟩
/-- A draw of a 256-bit message at one position holds a given input with chance at most 2^-256, as `Unbiased` asks. -/
theorem drawn (i : In) : pr ((unif Node).map fun b (_ : Fin 1) => ((first, b) : In)) (fun x => ∃ j, x j = i) ≤ 1 / 2 ^ 256 := by
  refine le_trans (le_of_eq ?_) ((pr_mono (unif Node) (E := fun b => ∃ _ : Fin 1, (first, b) = i) (E' := (· = i.2))
    (by rintro b ⟨_, rfl⟩; rfl)).trans (point i.2).le)
  simp only [pr, PMF.toOuterMeasure_map_apply]; rfl
end Vrf.Hash.Bias.Witness
