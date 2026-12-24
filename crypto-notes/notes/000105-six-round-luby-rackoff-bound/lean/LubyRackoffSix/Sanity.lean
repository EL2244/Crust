import LubyRackoffSix.Middle.Trees
import LubyRackoffSix.Outer.FirstRound
import Shared.Cryptography.Ideal.Permutations
import Shared.Probability.Triangular

/-!
# Checks on the definitions

The oracles and the known plaintexts are what their names say, and each of the games is lost by a weak cipher. `Abelian`
compares the networks with those of the shared library.
-/

namespace LubyRackoffSix
open Cryptography Function

variable {G H A B U : Type}

/-- With one user, the ideal world is the real world with a uniform permutation in place of the cipher. -/
theorem twoWayOracle_unif [Finite A] : twoWayOracle (unif (Equiv.Perm A)) = idealPermutation A := rfl

/-- The same holds with many users. -/
theorem multiUserOracle_unif [Finite U] [Finite A] : multiUserOracle U (unif (Equiv.Perm A)) = idealCipher U A := by
  rw [multiUserOracle, ← unif_fun]
  rfl

/-- The known plaintexts are pairwise distinct, and every such list is equally likely. -/
theorem knownPlaintexts_inputs [Fintype A] [Nonempty A] [DecidableEq A] {q : ℕ} (room : q ≤ Fintype.card A) (μ : Law (A → B))
    (x : Fin q → A) : ((knownPlaintexts q μ).map fun pairs i => (pairs i).1).mass x =
      if Injective x then 1 / ((Fintype.card A).descFactorial q : ℝ) else 0 := by
  obtain ⟨e⟩ : Nonempty (Fin q ↪ A) := Embedding.nonempty_of_card_le (by simpa using room)
  have inputs : ((knownPlaintexts q μ).map fun pairs i => (pairs i).1) = (unif (Fin q → A)).cond Injective := by
    simp only [knownPlaintexts, Law.bind_map, Law.map_map, Law.map_const]
    rfl
  rw [inputs, ← law_perm_comp e.injective, mass_law_perm_comp e.injective, Fintype.card_fin]

/-- One round leaves half of the block in view, and one query detects it. -/
theorem one_round_is_broken [Group G] [Group H] [Fintype G] [Fintype H] : ∃ D : QueryAlg (G × H) (H × G) Bool, D.AtMost 1 ∧
    1 - 1 / Fintype.card H ≤ D.advantage (forwardOracle (randomRound G H)) (randomOracle (G × H) (H × G)) := by
  classical
  refine ⟨.ask (1, 1) fun y => .ret (y.1 = 1), fun _ => trivial, le_trans ?_ (le_abs_self _)⟩
  have real : ((forwardOracle (randomRound G H)).pr fun O => (O (1, 1)).1 = 1) = 1 := (unif (H → G)).pr_eq_one fun _ => rfl
  have ideal : ((randomOracle (G × H) (H × G)).pr fun O => (O (1, 1)).1 = 1) = 1 / Fintype.card H := by
    rw [pr_unif_comp (law_apply (K := fun _ : G × H => H × G) (1, 1)) fun y : H × G => y.1 = 1,
      pr_unif_fst (· = 1), pr_unif_eq]
  simp only [QueryAlg.run, decide_eq_true_eq, real, ideal, le_refl]

/-- One known plaintext detects it as well. -/
theorem one_round_is_broken_by_known_plaintext [Group G] [Group H] [Fintype G] [Fintype H] {ε : ℝ}
    (h : Close ε (knownPlaintexts 1 (forwardOracle (randomRound G H))) (knownPlaintexts 1 (randomOracle (G × H) (H × G)))) :
    1 - 1 / Fintype.card H ≤ ε := by
  let E (pairs : Fin 1 → (G × H) × H × G) : Prop := (pairs 0).2.1 = (pairs 0).1.2
  have real : (knownPlaintexts 1 (forwardOracle (randomRound G H))).pr E = 1 :=
    (Law.ex_congr _ fun _ => (unif (H → G)).pr_eq_one fun _ => rfl).trans (Law.ex_const _ _)
  have ideal : (knownPlaintexts 1 (randomOracle (G × H) (H × G))).pr E = 1 / Fintype.card H := by
    refine (Law.ex_congr ((unif (Fin 1 → G × H)).cond Injective) fun x => ?_).trans (Law.ex_const _ _)
    exact (pr_unif_comp (law_apply (K := fun _ : G × H => H × G) (x 0)) fun y : H × G => y.1 = (x 0).2).trans
      ((pr_unif_fst (· = (x 0).2)).trans (pr_unif_eq _))
  linarith [h.pr_le E]

/-- The values of a random function at two points have a uniform quotient. -/
private theorem pr_quotient [Group G] [Fintype G] [Fintype A] {a b : A} (ne : a ≠ b) (c : G) :
    ((unif (A → G)).pr fun f => f b = c * f a) = 1 / Fintype.card G := by
  simpa only [nextWords, pr_law, one_mul, id] using pr_nextWords_eq_mul (u := fun _ : A => (1 : G)) (a := id) ne c

private theorem pr_quotient_fst [Group G] [Fintype G] [Fintype A] [Nonempty A] (c : G) :
    ((unif (Bool → G × A)).pr fun y => (y true).1 = c * (y false).1) = 1 / Fintype.card G :=
  (pr_unif_comp (law_pi_unif (X := fun _ : Bool => (Prod.fst : G × A → G)) fun _ => law_fst id)
    fun f => f true = c * f false).trans (pr_quotient Bool.false_ne_true c)

/-- Two encryptions with the same `x₁` tell four rounds from a permutation with advantage about `1/N`: they collide at `x₃`
with that probability, and then `x₄` keeps the quotient of the words `x₀`. -/
theorem four_rounds_are_broken [Group G] [Group H] [Fintype G] [Fintype H] [Nontrivial G] :
    ∃ D : QueryAlg (Bool × G × H) (G × H) Bool, D.AtMost 2 ∧
      1 / Fintype.card H - 2 / (Fintype.card G * Fintype.card H) ≤
        D.advantage (twoWayOracle (Ψ₄ G H)) (idealPermutation (G × H)) := by
  classical
  obtain ⟨g, ne⟩ := exists_ne (1 : G)
  refine ⟨.ask (true, 1, 1) fun y => .ask (true, g, 1) fun y' => .ret (y'.1 = g * y.1), fun _ _ => trivial,
    le_trans ?_ (le_abs_self _)⟩
  have third (a b : H) : ((unif (H → G)).pr fun f => f b = f a) =
      1 / Fintype.card G + (1 - 1 / Fintype.card G) * 𝟙[b = a] := by
    by_cases e : b = a
    · simp [e]
    · simpa [ind_neg e] using pr_quotient (G := G) (Ne.symm e) 1
  have real : ((twoWayOracle (Ψ₄ G H)).pr fun O => (O (true, g, 1)).1 = g * (O (true, 1, 1)).1) =
      1 / Fintype.card G + (1 - 1 / Fintype.card G) * (1 / Fintype.card H) := by
    change ((unif (H → G)).ex fun f₁ => (unif (G → H)).ex fun f₂ => (unif (H → G)).ex fun f₃ => (unif (G → H)).ex fun _ =>
      𝟙[g * f₁ 1 * f₃ (1 * f₂ (g * f₁ 1)) = g * (1 * f₁ 1 * f₃ (1 * f₂ (1 * f₁ 1)))]) = _
    simp only [Law.ex_const, one_mul, mul_assoc, mul_right_inj, ex_ind, third, Law.ex_add, Law.ex_const_mul]
    refine congrArg _ (congrArg _ ((Law.ex_congr _ fun f₁ => ?_).trans (Law.ex_const _ _)))
    simpa using pr_quotient (G := H) (a := f₁ 1) (b := g * f₁ 1) (by simpa using ne) 1
  have ideal : ((idealPermutation (G × H)).pr fun O => (O (true, g, 1)).1 = g * (O (true, 1, 1)).1) ≤
      1 / Fintype.card G + 1 / (Fintype.card G * Fintype.card H) := by
    have two : Injective fun c : Bool => if c then (g, (1 : H)) else (1, 1) := Bool.injective_iff.2 (by simpa using ne.symm)
    have close := (close_perm_comp two).pr_le fun y => (y true).1 = g * (y false).1
    rw [pr_quotient_fst, Fintype.card_bool, Nat.choose_self, Fintype.card_prod, Nat.cast_mul, Nat.cast_one] at close
    exact close
  simp only [QueryAlg.run, decide_eq_true_eq, real]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left ideal _)
  ring

/-- So four rounds do not satisfy the bound of Theorem 1.1, here for `N = 512` and `q = 2`. -/
theorem four_rounds_miss_the_bound : let Word := Multiplicative (ZMod 512)
    24 * 2 ≤ halfSize Word Word ∧
      ¬QueryIndist 2 (100 * 2 ^ 2 / halfSize Word Word ^ 2) (twoWayOracle (Ψ₄ Word Word)) (idealPermutation (Word × Word)) := by
  intro Word
  have card : Fintype.card Word = 512 := by simp [Word]
  have size : halfSize Word Word = 512 := by rw [halfSize, card, min_self]
  have : Nontrivial Word := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨D, few, wins⟩ := four_rounds_are_broken (G := Word) (H := Word)
  refine ⟨by omega, fun h => ?_⟩
  have bound := wins.trans (h D few)
  rw [size, card] at bound
  norm_num at bound

/-- Two users who share a key are detected with one query to each, however good the cipher is. -/
theorem shared_key_is_broken [Group G] [Group H] [Fintype G] [Fintype H] (μ : Law (G × H ≃ G × H)) :
    ∃ D : QueryAlg (Bool × Bool × G × H) (G × H) Bool, D.AtMost 2 ∧
      (∀ user, D.CostsAtMost (fun query => if query.1 = user then 1 else 0) 1) ∧
      1 - 1 / Fintype.card G ≤ D.advantage (μ.map fun π query => bothWays π query.2) (idealCipher Bool (G × H)) := by
  classical
  refine ⟨.ask (false, true, 1) fun y => .ask (true, true, 1) fun y' => .ret (y'.1 = 1 * y.1), fun _ _ => trivial,
    by rintro (_ | _) <;> simp [QueryAlg.CostsAtMost], le_trans ?_ (le_abs_self _)⟩
  have real : ((μ.map fun π (query : Bool × Bool × G × H) => bothWays π query.2).pr
      fun O => (O (true, true, 1)).1 = 1 * (O (false, true, 1)).1) = 1 := μ.pr_eq_one fun _ => (one_mul _).symm
  have ideal : ((idealCipher Bool (G × H)).pr fun O => (O (true, true, 1)).1 = 1 * (O (false, true, 1)).1) =
      1 / Fintype.card G :=
    (pr_unif_comp (law_pi_unif (X := fun (_ : Bool) (π : Equiv.Perm (G × H)) => π 1) fun _ => law_perm_apply 1)
      fun y => (y true).1 = 1 * (y false).1).trans (pr_quotient_fst 1)
  simp only [QueryAlg.run, decide_eq_true_eq, real, ideal, le_refl]

/-- The number `T` for two lists of four queries over the residues modulo 5. The numbers `T₁, T₁*, T₆, T₆*` are `2, 2, 6, 6` in
the first and `6, 2, 6, 0` in the second. -/
theorem alikePairs_example : let w (a b : ZMod 5) := (Multiplicative.ofAdd a, Multiplicative.ofAdd b)
    alikePairs ![w 0 0, w 0 1, w 0 2, w 1 2] ![w 0 0, w 0 1, w 0 2, w 1 0] = 4 ∧
      alikePairs ![w 0 0, w 1 0, w 3 0, w 0 1] ![w 0 0, w 1 0, w 1 1, w 1 3] = 2 := by
  simp only [alikePairs, agreements, Nat.card_eq_fintype_card]
  decide

/-- The setting of Lemmas 6.4 and 6.7 occurs: two balls in three bins, and an equation that one swap makes true. -/
theorem exists_switchable_scene : let Word := Multiplicative (ZMod 3)
    ∃ (w : Words (Fin 2) Word Word) (s : Scene w), s.g false ≠ s.g true ∧ w.Switchable s.Y s.t s.j s.X := by
  intro Word
  let v (a b : ZMod 3) : Fin 2 → Word := ![.ofAdd a, .ofAdd b]
  refine ⟨⟨v 0 0, v 0 1, v 0 1, v 0 0, by unfold Distinct; decide, by unfold Distinct; decide, by unfold Distinct; decide⟩,
    ⟨1, 0, v 0 2, v 0 0, by decide, rfl, by unfold Distinct; decide, by unfold Words.IsConfiguration Equations; decide⟩,
    by decide, {.ofAdd 1}, ?_⟩
  simp only [Saturated, NoOverlap, Words.Tied, Set.mem_singleton_iff]
  decide

end LubyRackoffSix
