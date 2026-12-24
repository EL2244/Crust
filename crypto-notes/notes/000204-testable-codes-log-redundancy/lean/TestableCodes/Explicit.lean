import TestableCodes.Construction.Constants
import TestableCodes.Explicit.Labels
import TestableCodes.Test.WindowHash

/-!
# The construction is explicit (Section 7.2)

The field and the local codes are constants. The algorithm lists the `O (n)` elements of the group
(`Explicit/Group.lean`), and finds the labels by linear algebra (`Explicit/Labels.lean`). The random hash has only
`O (n)` seeds, so the algorithm can go on to list all the hashes and keep the surjective ones. To sample the hash is
then to pick an entry of the list.

We use the calculus of the shared library. There `PTime e f` says that `f a` is computed in polynomial time from the
input `e a`. Likewise `PDec e p` says that `p a` is decided, and `Listed e ι` that all elements of `ι a` are listed. The
tactic `ptime` proves such claims by following the shape of a formula.
-/

namespace TestableCodes
open Complexity Matrix

-- A table of hashes, indexed by their seeds, is a deeply nested type.
set_option synthInstance.maxSize 512

variable {α F : Type} {e : α → Complexity.Tree} [Field F] [Fintype F] [Alphabet F] {r : ℕ} {δ : ℝ}
  (Λ : LocalCodes F r δ)

/-- The depth `ν` is logarithmic in `n₀`, so that `2 ^ ν` is polynomial. -/
theorem two_pow_depth_polynomial : PBound enc fun n₀ => 2 ^ depth F n₀ := by
  have logarithmic := PBound.two_pow_of_le_log (m := Nat.log (Fintype.card F ^ 8)) PTime.self.pbound 1 fun n₀ => by
    rw [one_mul, Nat.log2_eq_log_two]
    exact Nat.log_anti_left Nat.one_lt_two (Nat.one_lt_pow (by omega) Fintype.one_lt_card)
  exact (logarithmic.mul (.const (2 ^ 5))).of_le fun n₀ => (pow_add ..).le

/-- **The table of all hashes can be computed** in polynomial time. -/
theorem exists_computed_hashes [Coded F] {ν : α → ℕ} (hν : PTime e ν) (hG : Listed e fun a => G F (ν a)) (K : ℕ) :
    ∃ (n : α → ℕ) (Z : ∀ a, Labels Λ (ν a) (n a)), PTime e n ∧ PTime e fun a => (Z a).windowHash K := by
  obtain ⟨n, Z, labels⟩ := exists_computed_labels Λ hν hG
  have hn : PTime e n := .of_listed_fin labels.listed
  -- The entry (i, j) of a hash adds up one bit of each symbol that the window shows of the jth basic label.
  have entries (trace : F → F₂) {basis : ∀ a, Fin (n a) → G F (ν a) → F} (_ : PTime e basis) :
      PTime e fun a (seed : Seed F (ν a) K) =>
        Matrix.of fun i j => ∑ x, trace (seed.2.2 i x * basis a j (seed.1.point seed.2.1 x)) := by
    ptime [ptime_point]
  refine ⟨n, Z, hn, (entries (Algebra.trace F₂ F) labels).congr fun a => ?_⟩
  ext seed i j
  simp [Labels.windowHash, Labels.windowForm_apply, Labels.bit]

/-- A uniform seed, conditioned on a decidable event, is a uniform entry of a list that can be computed. -/
theorem exists_list_of_cond {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)]
    {E : ∀ a, Ω a → Prop} (hΩ : Listed e Ω) (hE : PDec (Complexity.ext e Ω) fun p => E p.1 p.2)
    (possible : ∀ a, 0 < (unif (Ω a)).pr (E a)) :
    ∃ (M : α → ℕ) (list : ∀ a, Fin (M a + 1) → Ω a), PTime e M ∧ PTime e list ∧
      ∀ a, law (list a) = (unif (Ω a)).cond (E a) := by
  have nonempty (a) : Nonempty {ω // E a ω} := nonempty_subtype.2 (Law.exists_of_pr_pos _ (possible a))
  have good := hΩ.subtype hE
  have hM : PTime e fun a => Nat.card {ω // E a ω} - 1 := by ptime
  obtain ⟨number, computed⟩ := Listed.exists_equiv (ι := fun a => Fin (Nat.card {ω // E a ω} - 1 + 1)) (by ptime) good
    fun a => by rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.sub_add_cancel Nat.card_pos]
  exact ⟨_, fun a j => number a j, hM, .lam computed.listed computed.unlam.subtypeVal,
    fun a => (law_equiv (number a) Subtype.val).trans (unif_cond_eq_law _).symm⟩

/-- **The algorithm.** Given `n₀`, it prints a list on which the random hash of Theorem 7.1 is uniform. -/
theorem exists_algorithm (K : ℕ)
    (possible : ∀ n₀ n (Z : Labels Λ (depth F n₀) n),
      0 < (law (Z.windowHash K)).pr fun φ => Function.Surjective (φ *ᵥ ·)) :
    ∃ algorithm : ℕ → HashList K, PolyTime algorithm ∧
      ∀ n₀, ∃ Z : Labels Λ (depth F n₀) (algorithm n₀).1, law (algorithm n₀).2.2 = Z.randomHash K := by
  classical
  let _ := numbered F
  -- List the group, and compute the hash of every seed.
  have hν : PTime enc (depth F) := by unfold depth; ptime
  obtain ⟨n, Z, hn, hashes⟩ := exists_computed_hashes Λ hν (listed_group hν two_pow_depth_polynomial) K
  -- Keep the seeds whose hash has full rank.
  have fullRank := PDec.eq (.matrixRank (.const F₂) (.fin hn.weaken) hashes.unlam) (.const (Fintype.card (Fin K)))
  obtain ⟨M, seed, hM, seeds, uniform⟩ := exists_list_of_cond
    (E := fun n₀ seed => Function.Surjective ((Z n₀).windowHash K seed *ᵥ ·)) hashes.listed
    (fullRank.congr fun _ => rank_eq_card_height_iff_surjective.symm) fun n₀ => possible n₀ _ (Z n₀)
  -- Print their hashes.
  have printed : PTime enc fun n₀ j => (Z n₀).windowHash K (seed n₀ j) :=
    .lam seeds.listed (.app _ _ hashes.weaken seeds.unlam)
  refine ⟨fun n₀ => ⟨n n₀, M n₀, fun j => (Z n₀).windowHash K (seed n₀ j)⟩, PTime.polyTime ?_, fun n₀ => ⟨Z n₀, ?_⟩⟩
  · exact .sigmaMk (δ := fun _ n => Σ M : ℕ, Fin (M + 1) → Hash K n) hn
      (.sigmaMk (δ := fun n₀ M => Fin (M + 1) → Hash K (n n₀)) hM printed)
  · rw [Labels.randomHash, ← unif_map ((Z n₀).windowHash K), Law.cond_map, ← uniform]
    rfl

end TestableCodes
