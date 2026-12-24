import OneQuantumParty.Decoys.HeavyPoints

/-!
# Reading with decoys (Lemma 10.6)

Eve draws `J` decoys, writes their answers over the oracle, and runs the learner on the result. Unless a decoy overlaps
Bob, that is exactly the decoy experiment. The decoy lemma and Pinsker's inequality then show that her new picture is
nearly right.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography
variable {X Y B Q : Type} [Fintype X] [DecidableEq X] {ξ : Picture X Y B Q} {k n T J : ℕ} {p q γ : ℝ}

namespace Decoys

/-- One of the decoys `l` shares an unread point with the view `v`. -/
def Overlap (ξ : Picture X Y B Q) (v : View X Y B) (l : List (View X Y B)) : Prop :=
  ∃ x ∈ v.queried ∩ ξ.unread, ∃ d ∈ l, x ∈ d.queried

/-- The decoys are sparse. -/
theorem pr_covered_le (light : ξ.Light View.queried p) {x : X} (unread : x ∈ ξ.unread) :
    ((draw ξ.views J).pr fun l => ∃ d ∈ l, x ∈ d.queried) ≤ J * p :=
  (pr_draw_exists_le _ _ J).trans (mul_le_mul_of_nonneg_left (light x unread) J.cast_nonneg)

theorem pr_overlap_le (light : ξ.Light View.queried p) (hp : 0 ≤ p) {v : View X Y B} (few : v.queried.card ≤ n) :
    (draw ξ.views J).pr (Overlap ξ v) ≤ n * (J * p) :=
  (Law.pr_exists_mem_le_card_mul _ _ fun _ hx => pr_covered_le light (mem_inter.1 hx).2).trans <|
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_le_card inter_subset_left).trans few))
      (mul_nonneg J.cast_nonneg hp)

variable [Fintype Y] [Nonempty Y] [Fintype Q] {A : List (View X Y B) → QueryAlg X Y (History X Y B)}
  {final : Law (History X Y B)}

/-- Step 4 of the attack. Eve draws the decoys, runs `A` on the oracle with their answers written over it, and outputs
the picture that belongs to the final history. -/
def eve (ξ : Picture X Y B Q) (J : ℕ) (A : List (View X Y B) → QueryAlg X Y (History X Y B)) :
    Law (QueryAlg X Y (Picture X Y B Q)) :=
  (draw ξ.views J).map fun l => ((A l).subst fun x => .ask x fun y => .ret (withCrowd (fun _ => y) l x)).map (after ξ)

omit [Fintype X] [DecidableEq X] [Fintype Y] in
@[simp] theorem withCrowd_const (H : X → Y) (l : List (View X Y B)) (x : X) :
    withCrowd (fun _ => H x) l x = withCrowd H l x := rfl

variable (runs : Runs ξ.views ξ.unread (T - ξ.spent) A (.start J) final)
include runs

/-- Eve records every point that she queries, and keeps to her budget. -/
theorem eve_queries (valid : ξ.Valid k T) : ∀ E ∈ (eve ξ J A).support, ∀ H,
    ξ.spent + (E.asked H).length ≤ (E.run H).spent ∧ (E.run H).spent ≤ T := by
  intro E mem H
  obtain ⟨l, -, rfl⟩ := Law.mem_support_map.1 mem
  have within := runs.within l (withCrowd H l)
  have count : ξ.spent + ((A l).asked (withCrowd H l)).length ≤ (after ξ ((A l).run (withCrowd H l))).spent := by
    rw [spent_after within, runs.count]
    omega
  simpa using And.intro count (valid_after valid within).spent

/-- A value in Eve's record is false only if it comes from a decoy. -/
theorem eve_sparse (light : ξ.Light View.queried p) (hp : 0 ≤ p) (H : X → Y) (x : X) :
    ((eve ξ J A).pr fun E => overwrite H (E.run H).record x ≠ overwrite H ξ.record x) ≤ J * p := by
  have cause (l : List (View X Y B))
      (lie : overwrite H (after ξ ((A l).run (withCrowd H l))).record x ≠ overwrite H ξ.record x) :
      x ∈ ξ.unread ∧ ∃ d ∈ l, x ∈ d.queried := by
    rw [overwrite_after] at lie
    have answer := (runs.truthful l (withCrowd H l) x).resolve_left fun none => lie (overwrite_of_none none _)
    have unread : x ∈ ξ.unread := (runs.within l (withCrowd H l)).1 (by simp [answer])
    rw [overwrite_of_some answer, overwrite_of_none (ξ.mem_unread.1 unread)] at lie
    exact ⟨unread, by_contra fun free => lie (ite_eq_right (by simpa [View.queried] using free))⟩
  simp only [eve, Law.pr_map, QueryAlg.run_map, QueryAlg.run_subst]
  refine (Law.pr_mono _ cause).trans ?_
  by_cases unread : x ∈ ξ.unread
  · exact (Law.pr_mono _ fun _ => And.right).trans (pr_covered_le light unread)
  · exact (Law.pr_eq_zero _ fun _ both => unread both.1).trans_le (by positivity)

/-- Up to the chance of an overlap, Eve's output is distributed as in the decoy experiment. -/
theorem ex_eve_le (v : View X Y B) (G : X → Y) {φ : Picture X Y B Q → ℝ} {c : ℝ} (bounded : ∀ ξ', |φ ξ'| ≤ c) :
    ((eve ξ J A).ex fun E => φ (E.run (ξ.oracle v G))) ≤
      (final.ex fun h => h.joint ξ.views v G * φ (after ξ h)) + (draw ξ.views J).pr (Overlap ξ v) * (2 * c) := by
  classical
  have experiment : (final.ex fun h => h.joint ξ.views v G * φ (after ξ h)) =
      (draw ξ.views J).ex fun l => φ (after ξ ((A l).run (withCrowd G (v :: l)))) := by
    simp [← runs.distribution, fit, History.start, History.oracle]
  rw [experiment, Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_add, eve, Law.ex_map]
  refine Law.ex_mono _ fun l => ?_
  rw [QueryAlg.run_map, QueryAlg.run_subst]
  split_ifs with overlap
  · refine (abs_le.1 (bounded _)).2.trans ?_
    linarith [(abs_le.1 (bounded (after ξ ((A l).run (withCrowd G (v :: l)))))).1]
  rw [zero_mul, add_zero, QueryAlg.run_congr (O := withCrowd G (v :: l)) fun x asked => ?_]
  have unread := runs.allowed l _ x asked
  rw [withCrowd_cons G fun own d hd => by_contra fun other =>
    overlap ⟨x, mem_inter.2 ⟨mem_domain.2 own, unread⟩, d, hd, mem_domain.2 other⟩]
  simp [Picture.oracle, overwrite_of_none (ξ.mem_unread.1 unread)]

/-- The error comes from overlaps and from the information that is left. -/
theorem eve_close [DecidableEq Y] [DecidableEq Q] (few : ∀ v ∈ ξ.views.support, v.queried.card ≤ n)
    (light : ξ.Light View.queried p) (hp : 0 ≤ p) (hγ : 0 < γ) {f : Picture X Y B Q → B → (X → Y) → Ket Q → ℝ}
    (tests : ∀ ξ' b H, IsTest (f ξ' b H)) :
    ((eve ξ J A).ex fun E => ξ.ex fun b H => f (E.run H) b (overwrite H (E.run H).record)) ≤
      (final.ex fun h => (after ξ h).ex (f (after ξ h)) + γ * mass (after ξ h).alice +
        information ξ.views ξ.alice h / (2 * γ)) + n * (J * p) * (2 * mass ξ.alice) := by
  let value (v : View X Y B) (G : X → Y) (ξ' : Picture X Y B Q) :=
    f ξ' v.memory (overwrite (ξ.oracle v G) ξ'.record) (ξ.alice G)
  calc _ = ξ.views.ex fun v => (unif (X → Y)).ex fun G => (eve ξ J A).ex fun E => value v G (E.run (ξ.oracle v G)) :=
        (Law.ex_comm _ ξ.views _).trans (Law.ex_congr _ fun v => Law.ex_comm ..)
    _ ≤ ξ.views.ex fun v => (unif (X → Y)).ex fun G =>
          (final.ex fun h => h.joint ξ.views v G * value v G (after ξ h)) + n * (J * p) * (2 * normSq (ξ.alice G)) :=
        Law.ex_mono_support _ fun v mem => Law.ex_mono _ fun G =>
          (ex_eve_le runs v G (φ := value v G) fun _ => (tests ..).bounded _).trans <| add_le_add le_rfl <|
            mul_le_mul_of_nonneg_right (pr_overlap_le light hp (few v mem)) (mul_nonneg two_pos.le (normSq_nonneg _))
    _ = (final.ex fun h => ξ.views.ex fun v => weighted (h.joint ξ.views v) fun G => value v G (after ξ h)) +
          n * (J * p) * (2 * mass ξ.alice) := by
        simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, Law.ex_comm _ final, weighted, mass]
    _ ≤ _ := by
        refine add_le_add (Law.ex_mono _ fun h => ?_) le_rfl
        simpa only [value, Picture.oracle, overwrite_after, overwrite_overwrite] using le_ex_after ξ h (tests _) hγ

end Decoys

/-- What a query can add to the entropy of Alice's side, per unit of influence: the better of the two bounds. -/
def entropyRate (n T range : ℕ) : ℝ := min (Real.log (T * range)) ((n + 1) * Real.log (2 * T))

open Decoys in
/-- **Reading with decoys (Lemma 10.6).** If the weights are at most `p`, then with `J` decoys Eve can bring them down
to any `q` at all. The error depends on the number `T` of her queries only through its logarithm. -/
theorem read_with_decoys [Fintype Y] [Nonempty Y] [Fintype Q] (valid : ξ.Valid k T) (hk : k ≤ n) (hT : 1 ≤ T)
    (light : ξ.Light View.queried p) (hp : 0 ≤ p) (hq : 0 < q) (hγ : 0 < γ) (S : View X Y B → Finset X) (J : ℕ) :
    ∃ eve next, ξ.Lightens next k T q S q ∧
      ξ.Leads eve next T (J * p)
        ((2 * n * J * p + γ + (n * entropyRate n T (Fintype.card Y) + 1) / (2 * γ * (J + 1))) * mass ξ.alice) := by
  classical
  have degree := valid.degree.mono subset_rfl hk
  obtain ⟨final, reaches, little⟩ : ∃ final, (heavyPoints ξ S q T).Reaches ξ.views (.start J) final ∧
      final.ex (information ξ.views ξ.alice) ≤ (n * entropyRate n T (Fintype.card Y) + 1) * mass ξ.alice / (J + 1) := by
    rcases min_choice (Real.log (T * Fintype.card Y)) ((n + 1) * Real.log (2 * T)) with rate | rate <;>
      rw [entropyRate, rate]
    · exact decoy_lemma ξ.views ξ.alice (heavyPoints ξ S q T) (Nat.sub_le ..) hT degree.sum_influence_le J
    · exact decoy_lemma_any_range ξ.views ξ.alice degree (heavyPoints ξ S q T) (Nat.sub_le ..) hT J
  obtain ⟨A, runs⟩ := reaches.exists_algorithm (History.within_start J)
  have lightens := lightens valid hq reaches
  refine ⟨eve ξ J A, _, lightens, eve_queries runs valid, eve_sparse runs light hp, fun f tests => ?_⟩
  refine (eve_close runs (fun v mem => (valid.queried v mem).trans hk) light hp hγ tests).trans ?_
  have total : (final.ex fun h => mass (after ξ h).alice) = mass ξ.alice := lightens.mass_eq
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, total, Law.ex_map, mul_comm (2 * γ),
    ← div_div _ _ (2 * γ)]
  linear_combination div_le_div_of_nonneg_right little (show 0 ≤ 2 * γ by positivity)

end OneQuantumParty
