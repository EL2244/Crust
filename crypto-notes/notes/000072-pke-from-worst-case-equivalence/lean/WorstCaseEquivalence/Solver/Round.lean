import WorstCaseEquivalence.Background.FieldArithmetic
import WorstCaseEquivalence.Background.SpanningSets
import WorstCaseEquivalence.Lattice.Cells
import WorstCaseEquivalence.Lattice.FewEquations
import WorstCaseEquivalence.Lattice.FindComponent
import WorstCaseEquivalence.Sensitivity.Measurement
import WorstCaseEquivalence.Solver.Rounds
import WorstCaseEquivalence.Solver.Split

/-!
# One round (Figure 4 and Section 9)

This is where the argument comes together. Suppose that the group `G` does not fix the code `C`. We draw enough random elements
of `G` to span its group ring, and take five steps.

1. Linear algebra gives a feature that `G` does not fix, or a subspace `D` over the prime field that it does not fix
   (`exists_split`).
2. In the second case, `G` fails to fix `D` within one component `E` of the group ring (`exists_component`).
3. If `D` imposes few equations there, it has a part of dimension at most `κ₀`, which is left to the search (`exists_small_pair`).
4. Otherwise the dual lattice gives striped cells, with directions that run along all the stripes (`exists_stripes`).
5. Then the attacker's sensitivity is a feature that `G` does not fix (`exists_measurement`).

The round does not ask which case it is in. It runs all five steps, and uses everything that they produce.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv PermGroups

section Informative
variable {F F' X : Type} [Field F] [Field F'] {n : ℕ} [MulAction (Perm (Fin n)) X] {C C' : LinearCode F (Fin n)}

/-- **Definition 9.1.** Every solution maps `x` to `x'`, and `G` does not fix `x`, unless it already fixes the code. -/
structure IsInformative (G : Subgroup (Perm (Fin n))) (C C' : LinearCode F (Fin n)) (x x' : X) : Prop where
  matched : ∀ g ∈ G, g • C = C' → g • x = x'
  uneven : ¬Fixes G C → ¬Fixes G x

/-- Matching an informative pair completes a round. The pair is for the group of the coset, after undoing one candidate `h`. -/
theorem IsInformative.isProgress {𝒞 : Coset n} {h : Perm (Fin n)} {x x' : X} (hh : h ∈ 𝒞.1)
    (solvable : (sending 𝒞.1 C C').Nonempty) (informative : IsInformative (groupOf 𝒞.1) C (h⁻¹ • C') x x') :
    IsProgress C C' 𝒞.1 (sending 𝒞.1 x (h • x')) := by
  refine ⟨fun _ hg => hg.1, fun g ⟨hg, solves⟩ => ⟨hg, ?_⟩, fun all g hg => ?_⟩
  · rw [← informative.matched _ (inv_mul_mem_groupOf hh hg) (by rw [mul_smul, solves]), mul_smul, smul_inv_smul]
  · have fixes : Fixes (groupOf 𝒞.1) C := of_not_not fun no => informative.uneven no fun g hg =>
      smul_left_cancel h (by rw [← mul_smul, (all.ge (𝒞.2.mul_mem hh hg)).2, (all.ge hh).2])
    obtain ⟨g₀, hg₀, rfl⟩ := solvable
    exact inv_smul_eq_iff.1 (mul_smul g₀⁻¹ g C ▸ fixes _ (inv_mul_mem_groupOf hg₀ hg))

/-- What is found out about each code: a feature from linear algebra, a feature from the attacker, and a small subspace. -/
abbrev Findings (F : Type) [Field F] (n : ℕ) : Type := Feature n × Feature n × LinearCode F (Fin n)

end Informative

variable {α : Type} {e : α → Tree} {n u : α → ℕ} {K : α → GivenField} {G : ∀ a, Subgroup (Perm (Fin (n a)))}
  {C C' : ∀ a, LinearCode (K a) (Fin (n a))}

@[ptime] theorem pact_features : PAct e (fun a => Fin (n a)) fun a => Feature (n a) :=
  ptime_smul_feature (by ptime) (by ptime)

@[ptime] theorem pact_codes {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)] (hF : PField e F) :
    PAct e (fun a => Fin (n a)) fun a => LinearCode (F a) (Fin (n a)) :=
  ptime_smul_code (by ptime) (by ptime) (by ptime)

/-- The standing assumptions of Theorem 5.1: the length is large, the characteristic larger, and the test has bias
`1 / u ≥ 2 ^ (-n)`. -/
structure Standing (n₀ : ℕ) {n : ℕ} (q u : ℕ) (T : Test n) : Prop where
  large : n₀ ≤ n
  characteristic : n < q
  pos : 0 < u
  le : u ≤ 2 ^ n
  separates : Separates T (1 / u)

/-- **With the test, equivalent codes give an informative pair in polynomial time.** Its first subspace has dimension at
most `κ₀`. -/
theorem exists_informative (hn : PTime e n) (hu : PTime e u) (hK : PTime e K) (hG : PTime e G) (hC : PTime e C) (hC' : PTime e C') :
    ∃ (find : ∀ a, Test (n a) → Law (Findings (𝔽 (K a).q) (n a) × Findings (𝔽 (K a).q) (n a))) (n₀ : ℕ),
      PQueries e (fun a => Trial (n a) (u a)) find ∧ ∀ a T, Standing n₀ (K a).q (u a) T → (∃ g ∈ G a, g • C a = C' a) →
        ((find a T).pr fun x => ¬(IsInformative (G a) (C a) (C' a) x.1 x.2 ∧ x.1.2.2.dim ≤ κ₀ (n a) (K a).q)) ≤
          2 / 2 ^ (3 * n a) := by
  -- Draw elements that span the group ring. All later steps may depend on them.
  obtain ⟨draw, hdraw, spans⟩ := exists_spanning_sampler hn hG
  have hΓ := PTime.var (e := e) (ι := fun a => Finset (Perm (Fin (n a))))
  replace hn := hn.weaken (ι := fun a => Finset (Perm (Fin (n a))))
  have hq := (btime_characteristic hK).weaken (ι := fun a => Finset (Perm (Fin (n a))))
  -- The five steps.
  obtain ⟨x, x', D, D', hx, hx', hD, hD', split⟩ := exists_split (G := fun p => G p.1) hn hK.weaken hΓ hC.weaken hC'.weaken
  obtain ⟨E, hE, component⟩ := exists_component hn hq hG.weaken hΓ hD
  obtain ⟨S, S', hS, hS', small⟩ := exists_small_pair hn hq hG.weaken hΓ hE hD hD'
  obtain ⟨stripes, n₁, hstripes, suit⟩ := exists_stripes hn hq hG.weaken hΓ hE
  obtain ⟨measure, n₂, hmeasure, measured⟩ :=
    exists_measurement hn hu.weaken hG.weaken (pact_codes (pfield_primeField hq)) hstripes hD hD'
  refine ⟨_, max n₁ n₂, .bind (Y := fun a => Findings (𝔽 (K a).q) (n a) × Findings (𝔽 (K a).q) (n a)) hdraw
    (hmeasure.map (fun p y => ((x p, y.1, S p), x' p, y.2, S' p)) (by ptime)), ?_⟩
  -- One of their results is informative.
  rintro a T ⟨large, characteristic, pos, le, separates⟩ ⟨g₀, hg₀, solves⟩
  refine (pr_bind_le_add (δ' := 1 / 2 ^ (3 * n a)) (by positivity) (spans a) fun Γ spanning => ?_).trans_eq (by ring)
  refine (Law.pr_map ..).trans_le (le_trans (Law.pr_mono _ fun y => mt ?_)
    (measured ⟨a, Γ⟩ T (le_of_max_le_right large) pos le separates))
  rintro ⟨y_matched, y_uneven⟩
  replace split := split ⟨a, Γ⟩ characteristic spanning
  obtain ⟨-, -, summand, x_or_D⟩ := split g₀ hg₀ solves
  replace component := component ⟨a, Γ⟩ characteristic spanning summand
  obtain ⟨S_matched, S_or_many⟩ := (small ⟨a, Γ⟩).2 characteristic spanning summand fun D_uneven _ => component D_uneven
  refine ⟨⟨fun g hg solves => ?_, fun C_uneven fixes => ?_⟩, (small ⟨a, Γ⟩).1⟩
  · obtain ⟨x_matched, D_matched, -⟩ := split g hg solves
    exact Prod.ext x_matched (Prod.ext (y_matched g hg D_matched) (S_matched g hg D_matched))
  · have D_uneven := (x_or_D C_uneven).neg_resolve_left fun g hg => congrArg (·.1) (fixes g hg)
    obtain ⟨big, many⟩ := (S_or_many D_uneven).neg_resolve_left fun g hg => congrArg (·.2.2) (fixes g hg)
    exact y_uneven (suit ⟨a, Γ⟩ _ (le_of_max_le_left large) big spanning (component D_uneven).1 many)
      fun g hg => congrArg (·.2.1) (fixes g hg)

/-- **The first half of a round** finds an informative pair and matches its features. What is left of the round is the search. -/
theorem exists_round {𝒞 : ∀ a, Coset (n a)} (iso : PIsomorphisms e n) (hn : PTime e n) (hu : PTime e u) (hK : PTime e K)
    (h𝒞 : PTime e 𝒞) (hC : PTime e C) (hC' : PTime e C') :
    ∃ (prepare : ∀ a, Test (n a) → Law (SearchTask (𝔽 (K a).q) (n a))) (n₀ : ℕ),
      PQueries e (fun a => Trial (n a) (u a)) prepare ∧
      ∀ a T, Standing n₀ (K a).q (u a) T → (sending (𝒞 a).1 (C a) (C' a)).Nonempty →
        ((prepare a T).pr fun task => ¬IsProgress (C a) (C' a) (𝒞 a).1 (search (κ₀ (n a) (K a).q) task).1) ≤ 2 / 2 ^ (3 * n a) := by
  have hF := pfield_primeField (btime_characteristic hK)
  obtain ⟨find, n₀, hfind, found⟩ := exists_informative hn hu hK h𝒞.subtypeVal.groupOf hC
    (ptime_smul_code (pfield_givenField hK) h𝒞.subtypeVal.pick.permInv hC')
  let task a (x : Findings (𝔽 (K a).q) (n a) × Findings (𝔽 (K a).q) (n a)) : SearchTask (𝔽 (K a).q) (n a) :=
    (⟨sending (sending (𝒞 a).1 x.1.1 (pick (𝒞 a).1 • x.2.1)) x.1.2.1 (pick (𝒞 a).1 • x.2.2.1), ((𝒞 a).2.sending _ _).sending _ _⟩,
      x.1.2.2, pick (𝒞 a).1 • x.2.2.2)
  refine ⟨_, n₀, hfind.map task (.pair (.subtypeMk ?_) (by ptime)), fun a T standing solvable => ?_⟩
  · have iso := iso.pull _ (ptree_ext (ι := fun a => Findings (𝔽 (K a).q) (n a) × Findings (𝔽 (K a).q) (n a)))
    exact iso.sending (fun p => (𝒞 p.1).2.sending _ _) (iso.sending (fun p => (𝒞 p.1).2) (by ptime) (by ptime) (by ptime))
      (by ptime) (by ptime)
  obtain ⟨g, solution⟩ := id solvable
  have picked := pick_mem ⟨g, solution.1⟩
  refine (Law.pr_map ..).trans_le (le_trans (Law.pr_mono _ fun x => mt ?_)
    (found a T standing ⟨_, inv_mul_mem_groupOf picked solution.1, by rw [mul_smul, solution.2]⟩))
  rintro ⟨informative, small⟩
  have progress := informative.isProgress picked solvable
  rw [search_eq (D' := pick (𝒞 a).1 • x.2.2.2) small (congrArg (·.2.2) (progress.keeps solution).2)]
  convert progress using 1
  ext g
  simp only [mem_sending, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, and_assoc]

end WorstCaseEquivalence
