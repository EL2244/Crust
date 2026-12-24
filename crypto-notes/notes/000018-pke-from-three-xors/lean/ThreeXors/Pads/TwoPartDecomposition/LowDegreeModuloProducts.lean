import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps

/-! # Low degree, up to cylinder intersections

Rules for the invariant `Low` of the halving arguments (Lemmas 17.18 and 18.22). It is monotone, is preserved by sums,
and holds for monomials of bounded degree and for short sums of cylinder intersections. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Pke.Keys Pke.BiasedNoise.Node

namespace Graded
variable {X : Type} {F : ℕ → Table X → Prop}

theorem zero (h : Graded F) (e : ℕ) : F e 0 := h.const e 0

theorem one (h : Graded F) (e : ℕ) : F e 1 := h.const e 1

/-- The grade of a product is at most the number of factors times their grade. -/
theorem prod (h : Graded F) {κ : Type} {e : ℕ} (s : Finset κ) {g : κ → Table X} (hg : ∀ k ∈ s, F e (g k)) :
    F (#s * e) (∏ k ∈ s, g k) := by
  induction s using Finset.cons_induction with
  | empty => rw [prod_empty]; exact h.one _
  | cons a s ha ih =>
    rw [prod_cons, card_cons, add_mul, one_mul, add_comm _ e]
    exact h.mul (hg a (mem_cons_self ..)) (ih fun k hk => hg k (mem_cons_of_mem hk))

end Graded

namespace Low
variable {X J L : Type} [Fintype J] [Fintype L] {H : J → Finset X} {η : L → Table X} {F F' : Table X → Prop}
    {d d' N N' : ℕ} {T T' : Table X}

/-- A short sum of cylinder intersections needs no polynomial. -/
theorem of_prodSum (h0 : F 0) (hT : ProdSum H N T) : Low H η F d N T :=
  ⟨fun _ => 0, T, fun _ => h0, fun _ _ => rfl, hT, by rw [sum_eq_zero fun M _ => zero_mul _, zero_add]⟩

theorem zero (h0 : F 0) : Low H η F d N 0 := of_prodSum h0 ProdSum.zero

theorem mono (h : Low H η F d N T) (hF : ∀ σ, F σ → F' σ) (hd : d ≤ d') (hN : N ≤ N') : Low H η F' d' N' T :=
  let ⟨co, B, a, b, c, e⟩ := h
  ⟨co, B, fun M => hF _ (a M), fun M hM => b M (lt_of_le_of_lt hd hM), c.mono hN, e⟩

theorem add (hadd : ∀ σ σ', F σ → F σ' → F (σ + σ')) (h : Low H η F d N T) (h' : Low H η F d N' T') :
    Low H η F d (N + N') (T + T') := by
  obtain ⟨co, B, a, b, c, e⟩ := h
  obtain ⟨co', B', a', b', c', e'⟩ := h'
  refine ⟨fun M => co M + co' M, B + B', fun M => hadd _ _ (a M) (a' M), fun M hM => ?_, c.add c', ?_⟩
  · show co M + co' M = 0
    rw [b M hM, b' M hM, add_zero]
  · rw [e, e', add_add_add_comm, ← sum_add_distrib]
    exact congrArg (· + (B + B')) (sum_congr rfl fun M _ => (add_mul ..).symm)

theorem sum (h0 : F 0) (hadd : ∀ σ σ', F σ → F σ' → F (σ + σ')) {κ : Type} (s : Finset κ) {g : κ → Table X}
    (hg : ∀ k ∈ s, Low H η F d N (g k)) : Low H η F d (#s * N) (∑ k ∈ s, g k) := by
  induction s using Finset.cons_induction with
  | empty => rw [sum_empty]; exact zero h0
  | cons a s ha ih =>
    rw [sum_cons, card_cons, add_mul, one_mul, add_comm _ N]
    exact add hadd (hg a (mem_cons_self ..)) (ih fun k hk => hg k (mem_cons_of_mem hk))

/-- A monomial of low degree with an admissible coefficient needs no cylinder intersections. -/
theorem monom (h0 : F 0) {σ : Table X} (hσ : F σ) {M : Finset L} (hM : #M ≤ d) : Low H η F d 0 (σ * ∏ l ∈ M, η l) := by
  classical
  refine ⟨fun M' => if M' = M then σ else 0, 0, fun M' => ?_, fun M' hM' => ite_eq_right fun e => ?_, ProdSum.zero, ?_⟩
  · show F (if M' = M then σ else 0)
    split_ifs
    exacts [hσ, h0]
  · rw [e] at hM'
    omega
  · beta_reduce
    rw [add_zero, sum_eq_single_of_mem M (mem_univ M) fun M' _ ne => by rw [ite_eq_right ne, zero_mul], ite_eq_left rfl]

end Low

end Pke.Halving
