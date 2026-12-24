import NodeStrings.LateClaim.ReplayDraw
/-! Side readings at the node, for any family Z of worlds that Late relates: a breach of any rule A that every accepting run of the validator keeps. -/
open Classical
namespace ByteValidator
open TapeTheorems ByteValidator.Core
variable {W : Warden} {n : Node} {ι : List ByteArray → W.Files} {δ U L T N : ℕ} (Z : Pg 0 (Σ h : Str, (Fin U → Str) → Pg U (Life U (fun m => W.hm (ι (ghost m).fl) = h) L [])))
/-- Late's world on the coins ρ. -/
noncomputable def lives (T N : ℕ) (ρ : Fin L → Coin) : World (W.live n ι δ) U := ⟨Z.then fun z => .out ⟨z.1, fun Y => (z.2 Y).then fun x =>
  (x.over ρ).then fun (m, o) => .out ((ghost m).c, m, fun _ => .out ((ghost m).bs, o))⟩, T, N⟩
theorem mean_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {x} (h : ∀ ω, f ω ≤ x) : mean f ≤ x := (mean_eq _ inferInstance f).trans_le (Law.E_le _ h)
theorem node_keeps (l : Late W n ι δ) {A : Cfg → List Str → Prop} (a : ∀ c f r g bs, W.run c f r g bs ≠ none → A c bs) :
    (mean fun ρ => (lives (n := n) (δ := δ) Z T N ρ).pr 0 fun P ω => ∃ o R, P.Ends ω o R ∧ ¬ A o.c o.bs) ≤ L / 2 ^ 109 :=
  (l U L T N Z fun c bs _ _ _ => ¬ A c bs).1.trans (add_le_of_nonpos_right (mean_le fun _ => (World.pr_eq ..).trans_le (Law.E_le _ fun _ => Law.E_le _ fun _ =>
    Law.E_le _ fun _ => Law.E_le _ fun _ => (ind_neg fun ⟨_, _, e, u⟩ => u (a _ _ _ _ _ (e.2.trans_ne nofun))).le)))
end ByteValidator
#print axioms ByteValidator.node_keeps
