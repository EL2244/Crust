import PRFDepth.LowerBounds.Generators
/-!
# A generator cannot output more bits than it has read

The strings that a construction outputs with some oracle are few. The adversary that accepts them does not depend on the oracle.
-/
noncomputable section
namespace PRFDepth
open Cryptography Shared Filter

variable {m : ℕ → ℕ}

/-- With answers of at most `B` bits, `r w` calls lead to at most `2 ^ (B w r)` results. -/
theorem InRounds.exists_results {α : Type} {r w l B : ℕ} {F : Oracle m → α} (h : InRounds r w (fun p : Point => p.1 ≤ l) F)
    (short : ∀ k ≤ l, m k ≤ B) : ∃ s : Finset α, s.card ≤ 2 ^ (B * w * r) ∧ ∀ f, F f ∈ s := by
  classical
  induction r generalizing F with
  | zero =>
    obtain ⟨a, same⟩ := h.exists_const
    exact ⟨{a}, by simp, fun f => by simp [same f]⟩
  | succ r ih =>
    obtain ⟨calls, next, narrow, ok, rest, same⟩ := h.exists_round
    choose s few mem using fun a => ih (rest a)
    refine ⟨Finset.univ.biUnion s, (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => few a).trans ?_,
      fun f => same f ▸ Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, mem _ f⟩⟩
    rw [Nat.mul_succ, pow_add, mul_comm, Finset.card_univ, Fintype.card_pi]
    refine Nat.mul_le_mul_left _ ((Finset.prod_le_pow_card _ _ (2 ^ B) fun q _ => ?_).trans ?_)
    · simpa using Nat.pow_le_pow_right two_pos (short _ (ok q q.2))
    · rw [pow_mul, Finset.card_univ, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by positivity) narrow

/-- An adversary that does not depend on the oracle is useless. -/
theorem exists_useless_of_fixed {G : Game m} (A : G.Adversary) {R : Reduction G (pseudorandomness m)} (hR : R.IsPolynomial) :
    ∃ f, Negligible (R.advantage f A) := by
  let idle : Construction m := { Domain _ := Unit, keyLength _ := 0, outputLength _ := 0, eval _ _ _ _ := 0 }
  obtain ⟨R', polynomial, same⟩ := hR.imitate (G' := idle.prgGame) (fun _ _ => ((), 0)) fun n x _ => A n x
  obtain ⟨H, -⟩ := exists_rough_bounds (g := idle) (r := 0) (w := 0) (l := 0) (σ := 1) (fun _ _ _ => .const 0) (.const 0)
    (fun _ => le_rfl) fun _ _ pos le => absurd (pos.trans le) (by simp)
  obtain ⟨f, T, -, -, useless⟩ := H.exists_useless (fun _ => R') fun _ => polynomial
  exact ⟨f, same f T ▸ useless 0⟩

/-- **The output is no longer than the seed and the answers together.** -/
theorem Construction.IsPRGFrom.output_le {G : Construction m} (secure : G.IsPRGFrom (pseudorandomness m)) {r w l B : ℕ → ℕ}
    (within : G.Within r w l) (short : ∀ n, ∀ k ≤ l n, m k ≤ B n) :
    ∀ᶠ n in atTop, G.outputLength n ≤ G.keyLength n + B n * w n * r n := by
  classical
  choose s few mem using fun n c seed => (within n seed c).exists_results (short n)
  let A : G.prgGame.Adversary := fun n u => decide (u.2 ∈ Finset.univ.biUnion (s n u.1))
  obtain ⟨R, polynomial, wins⟩ := secure 1
  obtain ⟨f, useless⟩ := exists_useless_of_fixed A polynomial
  by_contra longer
  refine wins f A (((not_eventually.1 longer).and_eventually (eventually_ge_atTop 2)).mono fun n ⟨long, two⟩ => ?_) useless
  have accepts (seed c) : A n (c, G.eval n f seed c) = true :=
    decide_eq_true (Finset.mem_biUnion.2 ⟨seed, Finset.mem_univ _, mem n c seed f⟩)
  have advantage : G.prgGame.advantage f n (A n) = 1 - acceptance A n := by simp [gap, acceptance, accepts]
  have rejects : acceptance A n ≤ 1 / 2 := by
    rw [acceptance, pr_unif_prod]
    refine Law.ex_le_const _ fun c => ?_
    have count : 2 * (Finset.univ.biUnion (s n c)).card ≤ 2 ^ G.outputLength n :=
      calc _ ≤ 2 * (2 ^ G.keyLength n * 2 ^ (B n * w n * r n)) := Nat.mul_le_mul_left _ <| by
            simpa using Finset.card_biUnion_le_card_mul Finset.univ _ _ fun seed _ => few n c seed
        _ ≤ _ := by
            rw [← pow_add, ← pow_succ']
            exact Nat.pow_le_pow_right two_pos (lt_of_not_ge long)
    rw [pr_unif, card_str, div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]
    simp only [A, decide_eq_true_eq, Finset.filter_univ_mem]
    exact_mod_cast count
  have : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast two)
  rw [advantage, pow_one]
  linarith

end PRFDepth
