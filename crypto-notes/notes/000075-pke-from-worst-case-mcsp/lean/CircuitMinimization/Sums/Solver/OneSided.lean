import BlockCiphers.ShortWitnesses.Summation.RemovingOneSidedCoordinates
import CircuitMinimization.Sums.Solver.LongerLabels

/-! # One-sided bits

A one-sided bit has no label for the value 0. We make one up, and share it by Shamir's scheme among the other one-sided bits, with the
number k of those that are 1 as the threshold. If the bit is 0, then k shares can be opened, and if it is 1, only k - 1 can. The imported
file constructs this two-sided instance (masked, filled) and its decoder (opened), and computes its distribution (law_filled).

The number k is unknown, so we try all values and check each answer against a label. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace CircuitMinimization.Sums
open Pke Finset
open Pke.Kdm (Str Coord)
open Polynomial

variable {X : Coord} {K : Type} [Field K] [Fintype K] [Bits K] [LinearBits K] (ξ : Option X.X ↪ K)

theorem finds_of_two_sided {D : Type} [Bits D] {S T : ℕ} {η : ℝ} {g : D → (X.X → F2) → X.X → X.Pad K}
    (circuit : HasCirc (fun p : D × _ => g p.1 p.2) T) (a : X.X)
    (h : (Coord.two X.X).Finds (fun (d : D × (X.X → X.X → K)) x => X.opened ξ (g d.1 x) d.2 x) (fun x => x) S η) :
    X.Finds g (· a) ((Fintype.card X.X + 1) * (T + S + len D + (Fintype.card X.X + 1) ^ 2 * len K + len K + 1) + 1)
      (η + 2 ^ Fintype.card X.X / Fintype.card K) := by
  classical
  obtain ⟨Ω, _, _, A, small, solves⟩ := h
  let Threshold := Fin (Fintype.card X.X + 1)
  let Coin := Ω × ∀ k : Threshold, X.X → degreeLT K k
  let Labels := X.X → F2 → X.Pad K
  let guess (ω : Coin) (v : D × Labels) (k : Threshold) : X.X → F2 := A ω.1 ((v.1, X.masked ξ (ω.2 k) v.2), X.filled ξ (ω.2 k) v.2)
  -- Answer 1 if some guess explains the label for the value 1.
  refine ⟨Coin, inferInstance, inferInstance, fun ω v => if ∃ k, (g v.1 (guess ω v k) a).1 = (v.2 a 1).1 then 1 else 0,
    fun ω => ?_, fun d x => ?_⟩
  · have guessed (k : Threshold) := (small ω.1).comp (IsShift.hasCirc
      (f := fun v : D × Labels => ((v.1, X.masked ξ (ω.2 k) v.2), X.filled ξ (ω.2 k) v.2))
      (by unfold Coord.masked Coord.filled; fun_prop))
    have check (k : Threshold) := (IsProj.comp_circ (g := fun Λ : X.X → X.Pad K => (Λ a).1) (by fun_prop)
      (circuit.comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk (guessed k)))).eqTest
      (IsProj.hasCirc (f := fun v : D × Labels => (v.2 a 1).1) (s := 0) (by fun_prop))
    refine (((HasCirc.prod_unary univ (fun _ b => b + 1) fun k _ => check k).op (fun b _ => b + 1)
      (IsProj.hasCirc (s := 0) (.const 0))).congr fun v => ?_).mono (le_of_eq ?_)
    · rw [← F2.prod_eq_ite (c := ¬∃ k, (g v.1 (guess ω v k) a).1 = (v.2 a 1).1) _ _ (by simp [guess])]
      by_cases h : ∃ k, (g v.1 (guess ω v k) a).1 = (v.2 a 1).1 <;> simp only [h, not_true, not_false_eq_true] <;> rfl
    · simp only [len_prod, len_fun, ZMod.card, card_univ, Threshold, Fintype.card_fin]
      ring
  rcases F2.eq_zero_or_one (x a) with zero | one
  · -- That label is uniform, and a guess can explain few of its values.
    let explained : Finset K := univ.image fun x' => (g d x' a).1
    have uniform : (law fun p : Coin × Labels => (p.2 a 1).1) = unif K :=
      (law_snd fun U : Labels => (U a 1).1).trans <|
        (law_comp (law_apply (K := fun _ => F2 → X.Pad K) a) fun u => (u 1).1).trans <|
        (law_comp (law_apply (K := fun _ : F2 => X.Pad K) 1) Prod.fst).trans (law_fst fun k => k)
    have rare : (unif K).pr (· ∈ explained) ≤ 2 ^ Fintype.card X.X / Fintype.card K := by
      have few : #explained ≤ 2 ^ Fintype.card X.X := card_image_le.trans (by simp)
      rw [show (unif K).pr (· ∈ explained) = #explained / Fintype.card K by rw [pr_unif, filter_univ_mem]]
      exact div_le_div_of_nonneg_right (by exact_mod_cast few) (Nat.cast_nonneg _)
    refine (Law.pr_mono _ fun p wrong => ?_).trans (((pr_of_law_eq uniform _).trans_le rare).trans
      (le_add_of_nonneg_left ((Law.pr_nonneg _ _).trans (solves (d, 0) x))))
    obtain ⟨k, hk⟩ : ∃ k, (g d (guess p.1 (d, X.plant (g d x) x p.2) k) a).1 = (p.2 a 1).1 := by
      simpa [zero, Coord.plant] using wrong
    exact mem_image.2 ⟨_, mem_univ _, hk⟩
  · -- At the true threshold the instance is planted, so the guess is x.
    let k : Threshold := ⟨#{a | X.live x a = 1}, Nat.lt_succ_of_le (card_le_univ _)⟩
    let Ξ := (X.X → degreeLT K k) × Labels
    let shares (ω : Ξ) := X.masked ξ ω.1 (X.plant (g d x) x ω.2)
    have planted : (law fun p : Coin × Labels => guess p.1 (d, X.plant (g d x) x p.2) k) =
        (unif Ξ).bind fun ω => law fun q : Ω × (X.X → F2 → K) =>
          A q.1 ((d, shares ω), plant₂ (X.opened ξ (g d x) (shares ω) x) x q.2) := by
      rw [← law_prod fun r : Ξ × Ω × (X.X → F2 → K) =>
          A r.2.1 ((d, shares r.1), plant₂ (X.opened ξ (g d x) (shares r.1) x) x r.2.2),
        ← law_equiv (Equiv.prodAssoc ..).symm, law_left_comm (Ω := Ξ)]
      exact law_prod_congr fun ω => (law_comp_fst (fun _ => law_apply (K := fun k : Threshold => X.X → degreeLT K k) k)
        fun r : Ξ => A ω ((d, shares r), X.filled ξ r.1 (X.plant (g d x) x r.2))).trans
          (law_comp_congr (Coord.law_filled ξ (x := x) (τ := k) rfl (g d x)) fun v => A ω ((d, v.1), v.2))
    have missed : ((unif (Coin × Labels)).pr fun p => guess p.1 (d, X.plant (g d x) x p.2) k ≠ x) ≤ η := by
      rw [← pr_law _ (· ≠ x), planted, Law.pr_bind]
      exact Law.ex_le_const _ fun ω => by simpa only [Coord.plant_two, pr_law] using solves (d, shares ω) x
    refine (Law.pr_mono _ fun p wrong found => wrong ?_).trans (missed.trans (le_add_of_nonneg_right (by positivity)))
    exact (ite_eq_left ⟨k, by simp [found, Coord.plant, one]⟩).trans one.symm

end CircuitMinimization.Sums
