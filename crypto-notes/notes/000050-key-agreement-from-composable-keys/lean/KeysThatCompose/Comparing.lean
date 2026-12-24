import KeysThatCompose.Background.Advice
import KeysThatCompose.Comparing.Separation
import KeysThatCompose.Comparing.Solver
import KeysThatCompose.Statements

/-!
# Whoever can compare keys can find them (Section 2.3 and Theorem 6.4)

Let `φ o` be the probability that Eve accepts two known pairs whose keys differ by `o`.

* `Tampering`: by tampering with known pairs under the key `g`, we measure `φ (g⁻¹ σ g v)` for any `σ` and `v`.
* `Separation`: if she is better than chance, then these values determine the 3-cycle `g⁻¹ σ g`.
* `Solver`: these 3-cycles determine `g`.

This file wires Eve and the rest of the solver's advice into a circuit.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography

namespace Comparing

/-- An Eve with advantage above `1 / S` tells any two 3-cycles apart, by more than ten units of `1 / (40 n S)`. -/
theorem exists_probe {n S : ℕ} {X : Type} [MulAction (EvenKey n) X] {x : X} {Eve : (Fin 2 → X × X) → F2}
    (large : 7 ≤ n) (pos : 0 < S)
    (notices : ∃ o : EvenKey n, 1 / S < |acceptance x Eve o - acceptance x Eve (1 : EvenKey n)|) (ρ ρ' : Cycle n) :
    ∃ v, ρ ≠ ρ' →
      10 < |(40 * n * S : ℕ) * acceptance x Eve (ρ.1 * v) - (40 * n * S : ℕ) * acceptance x Eve (ρ'.1 * v)| := by
  have posn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨o, varies⟩ := notices
  by_cases same : ρ = ρ'
  · exact ⟨1, absurd same⟩
  obtain ⟨v, apart⟩ := exists_separating (δ := 10 / (40 * n * S)) (acceptance_conj x Eve) large
    (lt_of_eq_of_lt (by field_simp; norm_num) varies) ρ.2 ρ'.2 (mt Subtype.ext same)
  refine ⟨v, fun _ => ?_⟩
  push_cast
  rwa [← mul_sub, abs_mul, abs_of_pos (by positivity), ← div_lt_iff₀' (by positivity)]

/-- A multiple of a probability, rounded down. -/
theorem exists_rounded (K : ℕ) {p : ℝ} (nonneg : 0 ≤ p) (le : p ≤ 1) : ∃ r : Fin (K + 1), |(r : ℕ) - K * p| ≤ 1 :=
  ⟨⟨⌊K * p⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_right K.cast_nonneg le))⟩,
    Nat.abs_floor_sub_le (mul_nonneg K.cast_nonneg nonneg)⟩

/-- The number of batches of two pairs that the solver reads, if Eve's advantage is above `1 / S`. -/
def batches (n S : ℕ) : ℕ := 2 * Nat.log 2 n * (40 * n * S) ^ 2

section
variable {α : Type} {e : α → Tree} {n S : α → ℕ} {C : ∀ n, Cipher (EvenKey n)} {x : ∀ a, (C (n a)).Block}
  {Eve : ∀ a, (Fin 2 → (C (n a)).Block × (C (n a)).Block) → F2} (hC : Cipher.IsEfficient C) (hn : PTime e n)
  (hS : PTime e S) (small : PCirc e Eve) (large : ∀ a, 7 ≤ n a) (pos : ∀ a, 0 < S a)
  (notices : ∀ a, ∃ o : EvenKey (n a),
    1 / S a < |acceptance (x a) (Eve a) o - acceptance (x a) (Eve a) (1 : EvenKey (n a))|)
include hC hn hS small large pos notices

/-- Good advice is short. It consists of Eve's gates, coins with which to run her, and two tables. -/
theorem exists_good_advice : ∃ (e' : α → Tree) (A : ∀ a, Advice (n a) (C (n a)).Block),
    Advised e e' ∧ PAdvice e' A ∧ ∀ a, (A a).IsGood (40 * n a * S a) (x a) (Eve a) := by
  choose probe separates using fun a => exists_probe (large a) (pos a) (notices a)
  choose expected expects using fun a (ρ ρ' : Cycle (n a)) => exists_rounded (40 * n a * S a)
    (acceptance_nonneg (x a) (Eve a) (ρ.1 * probe a ρ ρ')) (acceptance_le_one ..)
  obtain ⟨e₁, first, tables⟩ := exists_advised (e := e) (by have := listed_cycle hn; ptime)
    fun a => (probe a, expected a)
  have blocks := hC.pspace (n := n) (hn.pull id first.recover)
  obtain ⟨e₂, second, gates⟩ :=
    PCirc.exists_advised (e := e₁) (f := Eve) (small.imp fun _ h => ⟨h.1.pull id first.recover, h.2⟩)
  have hn₂ : PTime e₂ n := hn.pull id (first.trans second).recover
  have hS₂ : PTime e₂ S := hS.pull id (first.trans second).recover
  have action := hC.paction hn₂
  obtain ⟨e₃, estimate, third, hestimate, accurate⟩ := exists_estimate (e := e₂) (K := fun a => 40 * n a * S a)
    (test := fun a (p : EvenKey (n a) × EvenKey (n a) × (Fin 2 → (C (n a)).Block × (C (n a)).Block)) =>
      tampered (Eve a) p.1 p.2.1 p.2.2)
    (by unfold tampered verdict; ptime) (by have := action.bounded; ptime) (by ptime)
  have hprobe : PTime e₃ probe := tables.fst.pull id (second.trans third).recover
  have hexpected : PTime e₃ expected := tables.snd.pull id (second.trans third).recover
  have cycles := listed_cycle (n := n) (hn₂.pull id third.recover)
  exact ⟨e₃, fun a => ⟨estimate a, probe a, fun ρ ρ' => expected a ρ ρ'⟩, first.trans (second.trans third),
    ⟨hestimate, hprobe, by dsimp only; ptime⟩, fun a => ⟨accurate a, expects a, separates a⟩⟩

/-- So the solver is a circuit of polynomial size. -/
theorem exists_solver :
    ∃ A : ∀ a, (Fin (batches (n a) (S a)) → Fin 2 → (C (n a)).Block × (C (n a)).Block) → EvenKey (n a),
      PCirc e A ∧ ∀ a g, 2 / 3 ≤
        ((knownPairs (randomEncryption (EvenKey (n a)) (x a)) 2 g).iid (Fin (batches (n a) (S a)))).pr (A a · = g) := by
  obtain ⟨e', A, advised, efficient, good⟩ := exists_good_advice hC hn hS small large pos notices
  have hn' : PTime e' n := hn.pull id advised.recover
  have hS' : PTime e' S := hS.pull id advised.recover
  have hT' : PTime e' fun a => batches (n a) (S a) := by unfold batches; ptime
  have := hC.pspace hn'
  exact ⟨fun a => (A a).solver, advised.pcirc (.of_ptime (efficient.solver hn' hT')),
    fun a => (good a).pr_solver_eq (by linarith [large a]) (Nat.mul_pos (by linarith [large a]) (pos a)) le_rfl⟩

end

/-- A solver that reads `T` batches of two pairs can be run on any `2 T` or more pairs. -/
theorem exists_unbatched {G X : Type} [Group G] [MulAction G X] [Bits G] [Bits X] (μ : Law X) {T t s : ℕ}
    {A : (Fin T → Fin 2 → X × X) → G} (circ : HasCirc A s) (enough : T * 2 ≤ t) :
    ∃ B : (Fin t → X × X) → G, HasCirc B s ∧
      ∀ g, (knownPairs μ t g).pr (B · = g) = ((knownPairs μ 2 g).iid (Fin T)).pr (A · = g) := by
  refine ⟨fun pairs => A fun b j => pairs (Fin.castLE enough (finProdFinEquiv (b, j))), circ.comp_proj (by fun_prop),
    fun g => ?_⟩
  have part := Law.pi_map_comp (fun _ : Fin t => μ.map fun y => (y, g • y))
    ((Fin.castLE_injective enough).comp finProdFinEquiv.injective)
  exact congrArg (·.pr fun pairs => A (Function.curry pairs) = g) (part.trans (Law.pi_uncurry _))

end Comparing

open Comparing in
theorem comparing_keys_finds_them : ComparingKeysFindsThem := fun C hC => by
  -- One polynomial in `S` serves for all the cases `(n, S, x)` in which keys can be compared.
  let Case := {p : Σ n, ℕ × (C n).Block // 7 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧
    ¬ResistsComparison (EvenKey p.1) (randomEncryption (EvenKey p.1) p.2.2) p.2.1 (1 / p.2.1)}
  choose Eve circ notices using fun a : Case => exists_noticed _ a.2.2.2
  obtain ⟨e, advised, hn⟩ := exists_advised (e := fun a : Case => enc a.1.2.1) (X := fun a => Fin (a.1.2.1 + 1))
    (Listed.fin (PTime.succ PTree.self)).bounded fun a => ⟨a.1.1, Nat.lt_succ_of_le a.2.2.1⟩
  have hS : PTime e fun a : Case => a.1.2.1 := advised.recover
  have two (a : Case) : 2 ≤ a.1.2.1 := by linarith [a.2.1, a.2.2.1]
  obtain ⟨A, ⟨s, hs, small⟩, finds⟩ := exists_solver (n := fun a : Case => a.1.1) hC hn hS ⟨_, hS.pbound, circ⟩
    (·.2.1) (fun a => two_pos.trans_le (two a)) notices
  obtain ⟨c, le⟩ := (hs.pull_of_size id advised.short).exists_le_pow two
  refine ⟨c + 1, c.succ_pos, fun n large S hS x compares t many => ?_⟩
  let a : Case := ⟨⟨n, S, x⟩, large, hS, compares⟩
  have fits : s a ≤ S ^ (c + 1) := (le a).trans (Nat.pow_le_pow_right (two_pos.trans_le (two a)) c.le_succ)
  obtain ⟨B, circ, same⟩ := exists_unbatched (randomEncryption (EvenKey n) x) (small a) (t := t)
    (le_of_eq_of_le (show batches n S * 2 = _ by unfold batches; ring) many)
  exact ⟨B, circ.mono fits, fun g => (finds a g).trans (same g).ge⟩

end KeysThatCompose
