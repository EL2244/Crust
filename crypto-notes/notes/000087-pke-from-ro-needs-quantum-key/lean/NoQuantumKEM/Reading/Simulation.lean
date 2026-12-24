import NoQuantumKEM.Background.AaronsonAmbainis
import NoQuantumKEM.Reading.Betting
import Shared.Probability.Part

/-!
# What fools decision trees fools quantum algorithms

This is the main use of the Aaronson–Ambainis conjecture. A decision tree predicts the acceptance probability of a
quantum algorithm on all but a fraction `3 / 2 ^ k` of the oracles. For `k` a little above `S`, these exceptions are so
rare that no public key can single them out. So if the quantum algorithm saw a bias, the tree would see it too.
-/

noncomputable section
namespace NoQuantumKEM
open Cryptography (QueryAlg)

variable {X Y : Register} {α P : Type} {S Q d k : ℕ} {δ : ℝ}

theorem abs_ex_sub_le_of_rarely_far (μ : Law α) {f g : α → ℝ} {b : ℝ} (hf : ∀ a, f a ∈ Set.Icc 0 1)
    (hg : ∀ a, g a ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (rare : μ.pr (fun a => δ < |f a - g a|) ≤ b) :
    |μ.ex f - μ.ex g| ≤ δ + b := by
  have le_one (a : α) : |f a - g a| ≤ 1 := Real.dist_le_of_mem_Icc_01 (hf a) (hg a)
  calc _ ≤ μ.ex fun a => |f a - g a| := μ.abs_ex_sub_le fun _ => le_rfl
    _ ≤ δ + μ.pr fun a => δ < |f a - g a| := μ.ex_le_add_pr hδ le_one fun _ => not_lt.1
    _ ≤ _ := by linarith

/-- A classical algorithm can be fed altered answers. -/
theorem exists_run_altered {g : QueryAlg X Y α} (depth : g.AtMost d) (alter : X → Y → Y) :
    ∃ g' : QueryAlg X Y α, g'.AtMost d ∧ ∀ H, g'.run H = g.run fun x => alter x (H x) := by
  induction g generalizing d with
  | ret a => exact ⟨.ret a, depth, fun _ => rfl⟩
  | ask x next ih =>
    cases d with
    | zero => exact False.elim depth
    | succ d =>
      choose next' depth' run using fun y => ih y (depth y)
      exact ⟨.ask x fun y => next' (alter x y), fun _ => depth' _, fun H => run _ H⟩

variable [AddCommGroup Y]

/-- Theorem 6.3 for a uniform extension of a table. -/
theorem simulation_in_leaf {f : (X → Y) → ℝ} (h : IsAcceptance f Q) (D : Table X Y) (hQ : 1 ≤ Q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 1 ≤ k) :
    ∃ g : QueryAlg X Y ℝ, g.AtMost ⌊2 ^ 26 * Q ^ 5 * k ^ 3 / δ ^ 3⌋₊ ∧ (∀ H, g.run H ∈ Set.Icc 0 1) ∧
      (unif (X → Y)).pr (fun U => δ < |f (reprogram D U) - g.run (reprogram D U)|) ≤ 3 / 2 ^ k := by
  obtain ⟨g, depth, bounded, accurate⟩ := (h.reprogram D).simulation hQ hδ hδ1 hk
  -- This tree expects uniform answers on the points of `D` too. Give it the fixed answers `G` that suit it best.
  let mix (G U : X → Y) : X → Y := fun x => if D x = none then U x else G x
  let Wrong (U : X → Y) : Prop := δ < |f (reprogram D U) - g.run U|
  obtain ⟨G, best⟩ := (unif (X → Y)).exists_le_ex fun G => (unif (X → Y)).pr fun U => Wrong (mix G U)
  have average : (unif (X → Y)).ex (fun G => (unif (X → Y)).pr fun U => Wrong (mix G U)) = (unif (X → Y)).pr Wrong :=
    (pr_unif_prod fun p : (X → Y) × (X → Y) => Wrong (mix p.1 p.2)).symm.trans
      (pr_unif_comp (law_piecewise (K := fun _ : X => Y) fun x => D x = none) Wrong)
  obtain ⟨g', depth', run⟩ := exists_run_altered depth fun x y => if D x = none then y else G x
  refine ⟨g', depth', fun H => run H ▸ bounded _, le_trans (Law.pr_mono _ fun U wrong => ?_)
    (best.trans (average.trans_le accurate))⟩
  have same : reprogram D (mix G U) = reprogram D U ∧ mix G (reprogram D U) = mix G U := by
    constructor <;> funext x <;> cases entry : D x <;> simp [mix, reprogram, entry]
  rw [show g'.run (reprogram D U) = g.run (mix G (reprogram D U)) from run _, same.2, ← same.1] at wrong
  exact wrong

/-- An algorithm that knows the public key and the leaf, and makes `Q` quantum queries, can hardly tell the real oracle
from a uniform extension of the leaf. -/
def LooksUniform (pk : (X → Y) → Law P) (T : P → DecisionTree X Y) (Q : ℕ) (δ : ℝ) : Prop :=
  ∀ f : P → Table X Y → (X → Y) → ℝ, (∀ p D, IsAcceptance (f p D) Q) →
    |(joint pk).ex (fun ω => f ω.1 (leaf (T ω.1) ω.2) ω.2) -
      (joint pk).ex fun ω => (unif (X → Y)).ex fun U => f ω.1 (leaf (T ω.1) ω.2) (reprogram (leaf (T ω.1) ω.2) U)| ≤ δ

/-- **Lemma 9.3(b).** -/
theorem FoolsTrees.looksUniform [Fintype P] {pk : (X → Y) → Law P} {T : P → DecisionTree X Y}
    (fools : FoolsTrees pk T ⌊2 ^ 26 * Q ^ 5 * k ^ 3 / δ ^ 3⌋₊ δ) (reveals : RevealsAtMost pk S) (hQ : 1 ≤ Q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 6 * 2 ^ S / 2 ^ k ≤ δ) : LooksUniform pk T Q (4 * δ) := by
  intro f accepts
  have keys : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ one_le_two
  have k_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun zero => by rw [zero, pow_zero, div_one] at hk; linarith
  choose g depth bounded accurate using fun p D => simulation_in_leaf (accepts p D) D hQ hδ hδ1 k_pos
  -- The trees are close to the algorithms for the real oracle and for the uniform one, and cannot tell the two apart.
  have real := abs_ex_sub_le_of_rarely_far (joint pk) (fun ω => (accepts ω.1 (leaf (T ω.1) ω.2)).mem_Icc ω.2)
    (fun ω => bounded ω.1 (leaf (T ω.1) ω.2) ω.2) hδ.le
    (reveals.pr_le_of_rare_in_leaves T (E := fun p D H => δ < |f p D H - (g p D).run H|) accurate)
  have uniform := (joint pk).abs_ex_sub_le_const fun ω => abs_ex_sub_le_of_rarely_far (unif (X → Y))
    (fun _ => (accepts _ _).mem_Icc _) (fun _ => bounded _ _ _) hδ.le (accurate ω.1 (leaf (T ω.1) ω.2))
  have trees := fools g depth bounded
  simp only [surprise, Law.ex_sub] at trees
  have rare : (2 : ℝ) ^ S * (3 / 2 ^ k) = 6 * 2 ^ S / 2 ^ k / 2 := by ring
  have rarer : (3 / 2 ^ k : ℝ) ≤ 2 ^ S * (3 / 2 ^ k) := le_mul_of_one_le_left (by positivity) keys
  rw [abs_le] at real uniform trees ⊢
  exact ⟨by linarith [real.1, uniform.2, trees.1], by linarith [real.2, uniform.1, trees.2]⟩

end NoQuantumKEM
