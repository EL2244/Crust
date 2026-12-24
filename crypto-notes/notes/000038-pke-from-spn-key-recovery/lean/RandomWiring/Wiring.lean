import RandomWiring.Wiring.Covering
import RandomWiring.Wiring.Gadgets
import RandomWiring.Wiring.Parameters
import RandomWiring.Wiring.SecondMoment

/-!
# Two gadgets in a random wiring

This is Section 12. Nothing is planted: almost every wiring has, by chance, what the attacker needs.

1. There is a double path of constant length (`SecondMoment`). We condition on it and reveal the rest lazily.
2. Its neighbourhood is a forest (`Forests`), so it is a gadget in either window (`Gadgets`).
3. The wires below a gadget are few enough for each side wire to have a control (`SideWires`).
4. The searches down from the two targets meet, which gives injection wires (`Injection`).
5. The search up from almost any node of round 1 (`Upward`) meets the search down from the upper target (`Covering`).

The paper takes two disjoint double paths, and conditions on both gadgets. Here one double path serves both gadgets,
since all rounds have the same wiring, and we condition on nothing else. We call it the *seed*. An *address* gives the
directions for a walk from the seed. It makes sense before the wiring is known, so we can take union bounds over
addresses. A *search* is a set of addresses that are followed to reveal a part of the wiring. `Rare a μ k E` says that
the event `E` has probability at most `a ^ -k`.
-/

namespace RandomWiring
open Finset Filter Exploration

variable {a h : ℕ} {route : Route a} {P : Windows}

/-- **Definition 12.2.** A wiring is *good* if both windows contain gadgets whose wires the attacker can control. -/
def Wiring.Good (W : Wiring a h) (route : Route a) (P : Windows) : Prop :=
  ∃ (G₁ : Gadget W route P.H₁) (G₂ : Gadget W route P.H₂), W.HasControls P G₁.bottom G₂.bottom

/-- Once a double path is given, the wiring is likely to be good. -/
theorem good_given_path {W₀ : Wiring a h} {d g : ℕ} (path : DoublePath W₀ route) (short : 8 * path.length ≤ g)
    (large : Large a h P #path.seed.columns d g) : Rare a (given path.seed.ports W₀) g fun W =>
      ¬(path.seed.IsForest (path.seed.ball (4 * path.length)) W ∧ W.Good route P) := by
  have X : Setting path.seed W₀ P d g := ⟨large, path.mateClosed⟩
  have := X.levels
  have forest := X.forest (k := g + 1) rfl (Nat.le_succ _) (path.seed.isSearch_ball (2 * P.H₁))
    (X.card_ball_le (by omega)) (by omega)
  have controls := X.hasControls ⟨path.bottomAddresses P.H₁ (by omega), path.bottomAddresses P.H₂ (by omega)⟩
  refine le_trans (Law.pr_mono_support _ fun W mem => mt ?_) (forest.and X.two_le controls)
  rintro ⟨forest, controls⟩
  have smaller {R : ℕ} (le : R ≤ 2 * P.H₁) : path.seed.IsForest (path.seed.ball R) W :=
    forest.mono fun α mem => Seed.mem_ball.2 ((Seed.mem_ball.1 mem).imp_right fun short => short.trans le)
  have gadget (H : ℕ) (pos : 0 < H) (height : g ≤ H ∧ H ≤ P.H₁) :
      ∃ G : Gadget W route H, (path.bottomAddresses H pos).Names W G.bottom := by
    have small : (#path.seed.columns + #(path.seed.ball (2 * H))) * a ≤ a ^ (3 * H) := by
      grw [path.seed.card_ball_le X.two_le, X.small_ball H height.1]
    exact (path.transfer (mem_support_given.1 mem)).exists_gadget H pos (short.trans height.1) small
      (smaller (R := 2 * H) (by omega))
  obtain ⟨G₁, names₁⟩ := gadget P.H₁ (by omega) (by omega)
  obtain ⟨G₂, names₂⟩ := gadget P.H₂ (by omega) (by omega)
  exact ⟨smaller (by omega), G₁, G₂, controls _ _ names₁ names₂⟩

/-- **Proposition 12.3.** A uniform wiring is good with probability `1 - o(1)`, uniformly in the windows. -/
theorem most_wirings_are_good (three_le : 3 ≤ a) (route : Route a) {δ : ℝ} (δ_pos : 0 < δ) :
    ∀ᶠ h in atTop, ∀ P : Windows, P.Fit (diffusion a h) → ((unif (Wiring a h)).pr fun W => ¬W.Good route P) ≤ δ := by
  have two_le : 2 ≤ a := by omega
  obtain ⟨K, has_path⟩ := likely_of_given_path two_le route (ε := δ / 4) (by positivity)
  obtain ⟨g₀, small⟩ := exists_nat_ge (4 / δ)
  filter_upwards [has_path, eventually_exponents three_le (2 * (K + 1)) (g₀ + 8 * K)] with h has_path large P fit
  obtain ⟨d, g, le, large⟩ := large P fit
  have small : 1 / (a : ℝ) ^ g ≤ δ / 4 := by
    rw [← one_div_div 4 δ]
    exact one_div_le_one_div_of_le (by positivity)
      (small.trans (by exact_mod_cast (show g₀ ≤ g by omega).trans (Nat.lt_pow_self two_le).le))
  refine (has_path (fun W => W.Good route P) ?_).trans (by linarith)
  rintro W₀ path rfl
  exact le_trans (good_given_path path (by omega) (large _ path.card_columns_le)) small

end RandomWiring
