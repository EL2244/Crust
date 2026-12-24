import MappingClasses.Definitions
import GraphIsomorphism.Main
import Shared.Complexity.PolyTime
import Shared.Complexity.Machines.Time

/-!
# Quasipolynomial time

A problem that reduces to graph isomorphism can be decided in time `n ^ O(log n)` on inputs of `n` bits. This gives the
remark after Theorem 1.1. The test for graphs is that of note 000178 on graph isomorphism. It rests on two published
consequences of the classification of finite simple groups, `Schreier` and `Cameron`, which are hypotheses there and
here.
-/

noncomputable section

namespace MappingClasses

open Complexity GraphIsomorphism

/-- Putting a polynomial in `L` in place of `L` changes `L ^ log L` only polynomially. -/
private theorem pow_log_le {n L c : ℕ} (small : n ≤ (L + 1) ^ c) :
    n ^ Nat.log 2 n ≤ (L + L ^ Nat.log 2 L + 1) ^ (2 * (2 * (c * c))) := by
  have below : 2 ^ (Nat.log 2 L * Nat.log 2 L) ≤ L ^ Nat.log 2 L := by
    obtain rfl | ne := eq_or_ne L 0
    exacts [by simp, pow_mul 2 _ _ ▸ Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ne) _]
  have above : n ≤ 2 ^ ((Nat.log 2 L + 1) * c) :=
    pow_mul 2 _ c ▸ small.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two L) c)
  generalize Nat.log 2 L = l at *
  have := Nat.one_le_two_pow (n := l * l)
  have square : (l + 1) * (l + 1) ≤ 2 * (l * l + 1) := by nlinarith [two_mul_le_add_sq l 1]
  calc n ^ Nat.log 2 n ≤ (2 ^ ((l + 1) * c)) ^ ((l + 1) * c) :=
        (Nat.pow_le_pow_left above _).trans <| Nat.pow_le_pow_right (Nat.two_pow_pos _) <|
          (Nat.log_mono_right above).trans_eq (Nat.log_pow one_lt_two _)
    _ ≤ (2 ^ (l * l + 1)) ^ (2 * (c * c)) := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right two_pos (by linarith [Nat.mul_le_mul_right (c * c) square])
    _ ≤ _ := by
        rw [pow_mul _ 2 (2 * _), pow_two, pow_succ]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _

/-- The graph on `n` vertices that has the edges of `H`. The test wants both of its graphs on the same vertices. -/
private def resize (H : GraphCode) (n : ℕ) (u v : Fin n) : Bool := ∃ u' v', u'.val = u.val ∧ v'.val = v.val ∧ H.2 u' v'

/-- Whatever reduces to graph isomorphism can be decided in time `n ^ O(log n)`. -/
theorem exists_quasipolynomial_test (schreier : Schreier) (cameron : Cameron) {α : Type} [Coded α]
    {reduce : α → GraphCode × GraphCode} (fast : PolyTime reduce) :
    ∃ test : α → Bool, PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) test ∧
      ∀ a, test a ↔ Isomorphic (reduce a).1 (reduce a).2 := by
  obtain ⟨test, time, right⟩ := isomorphism_of_graphs schreier cameron
  let pair (G : GraphCode × GraphCode) : GraphPair := ⟨G.1.1, G.1.graph, GraphCode.graph ⟨G.1.1, resize G.2 G.1.1⟩⟩
  have graph : PolyTime GraphCode.graph := by
    have table : PolyTime fun (G : GraphCode) u v => open Classical in decide (G.graph.Adj u v) := by
      dsimp only [GraphCode.graph, SimpleGraph.fromRel]
      polytime
    exact table
  refine ⟨fun a => (reduce a).1.1 = (reduce a).2.1 && test (pair (reduce a)), ?_, fun a => ?_⟩
  · have input : PolyTime fun a => pair (reduce a) := by dsimp only [pair]; polytime
    have answer : PolyTime fun p : α × α × Bool => (reduce p.1).1.1 = (reduce p.1).2.1 && p.2.2 := by polytime
    obtain ⟨c, small⟩ : PBound enc fun a => (reduce a).1.1 := PTime.pbound (by polytime)
    exact ((time.keep input).map answer).mono ⟨_, fun a => pow_log_le (codeLength_eq a ▸ small a)⟩
  · beta_reduce
    obtain ⟨⟨n, G⟩, m, H⟩ := reduce a
    obtain rfl | ne := eq_or_ne n m
    · have same : resize ⟨n, H⟩ n = H := by ext; simp [resize, Fin.val_inj]
      dsimp only [pair]
      rw [same]
      simp [right, Isomorphic]
    · exact iff_of_false (by simp [ne]) fun ⟨φ⟩ => ne (by simpa using Fintype.card_congr φ.toEquiv)

end MappingClasses
