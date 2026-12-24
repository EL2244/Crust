import WorstCaseEquivalence.Solver.Search
import Shared.Cryptography.Approximate.Loops

/-!
# Any uneven feature will do (Sections 2.1 and 9.4)

The solver keeps a coset of candidates that contains all solutions. A round discards some candidates unless all are solutions,
and a proper subcoset has at most half the size. So after `n²` rounds any candidate is a solution. The solver checks its answer, and
therefore only equivalent codes need to be analyzed.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv PermGroups

variable {F : Type} [Field F] {n : ℕ}

/-- What a round achieves: it keeps all solutions, and it discards something unless all candidates are solutions. -/
structure IsProgress (C C' : LinearCode F (Fin n)) (𝒞 𝒞' : Set (Perm (Fin n))) : Prop where
  subset : 𝒞' ⊆ 𝒞
  keeps : sending 𝒞 C C' ⊆ 𝒞'
  proper : 𝒞' = 𝒞 → ∀ g ∈ 𝒞, g • C = C'

theorem two_mul_ncard_le {𝒞 𝒞' : Coset n} (subset : 𝒞'.1 ⊆ 𝒞.1) (ne : 𝒞'.1 ≠ 𝒞.1) : 2 * 𝒞'.1.ncard ≤ 𝒞.1.ncard := by
  obtain empty | ⟨h, hh⟩ := 𝒞'.1.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨g, hg, new⟩ := Set.exists_of_ssubset (subset.ssubset_of_ne ne)
  have shifted : 𝒞'.1.ncard ≤ (𝒞.1 \ 𝒞'.1).ncard :=
    Set.ncard_le_ncard_of_injOn (g * h⁻¹ * ·)
      (fun x hx => ⟨𝒞.2 hg (subset hh) (subset hx), fun mem => new (by simpa using 𝒞'.2 mem hx hh)⟩) fun _ _ _ _ => mul_left_cancel
  have := Set.ncard_union_eq (Set.disjoint_sdiff_right (s := 𝒞'.1) (t := 𝒞.1))
  rw [Set.union_sdiff_cancel subset] at this
  omega

open Classical in
/-- Picks a candidate, and checks it. -/
def finalAnswer (I : TwoCodes F n) (G : Subgroup (Perm (Fin n))) (𝒞 : Coset n) : Option (Perm (Fin n)) :=
  if pick 𝒞.1 ∈ G ∧ pick 𝒞.1 • LinearCode.ofGenerator I.1 = .ofGenerator I.2 then some (pick 𝒞.1) else none

/-- The solver that is built from a round. -/
def solveBy (round : Coset n → Law (Coset n)) (I : TwoCodes F n) (G : Subgroup (Perm (Fin n))) : Law (Option (Perm (Fin n))) :=
  (randomSteps (fun _ : Fin (n ^ 2) => round) ⟨G, isCoset_coe G⟩ (n ^ 2)).map (finalAnswer I G)

/-- If there is a solution among the candidates, the round makes progress except with probability `δ`. -/
def MakesProgress (C C' : LinearCode F (Fin n)) (round : Coset n → Law (Coset n)) (δ : ℝ) : Prop :=
  ∀ 𝒞 : Coset n, (sending 𝒞.1 C C').Nonempty → ((round 𝒞).pr fun 𝒞' => ¬IsProgress C C' 𝒞.1 𝒞'.1) ≤ δ

/-- After `t` rounds a solution is left, and either all candidates are solutions or they have been halved `t` times. -/
private structure OnCourse (C C' : LinearCode F (Fin n)) (G : Subgroup (Perm (Fin n))) (t : ℕ) (𝒞 : Coset n) : Prop where
  subset : 𝒞.1 ⊆ G
  solvable : (sending 𝒞.1 C C').Nonempty
  halved : (∀ g ∈ 𝒞.1, g • C = C') ∨ 2 ^ t * 𝒞.1.ncard ≤ 2 ^ n ^ 2

variable {C C' : LinearCode F (Fin n)} {G : Subgroup (Perm (Fin n))} {𝒞 𝒞' : Coset n} {t : ℕ}

private theorem OnCourse.start (h : (sending (G : Set (Perm (Fin n))) C C').Nonempty) : OnCourse C C' G 0 ⟨G, isCoset_coe G⟩ := by
  refine ⟨subset_rfl, h, .inr ?_⟩
  calc 2 ^ 0 * (G : Set (Perm (Fin n))).ncard ≤ Nat.card (Perm (Fin n)) := (one_mul _).trans_le (Set.ncard_le_card _)
    _ ≤ Nat.card (Fin n → Fin n) := Nat.card_le_card_of_injective _ DFunLike.coe_injective
    _ ≤ (2 ^ n) ^ n := by simpa using Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ n ^ 2 := by rw [← pow_mul, sq]

private theorem OnCourse.step (h : OnCourse C C' G t 𝒞) (progress : IsProgress C C' 𝒞.1 𝒞'.1) : OnCourse C C' G (t + 1) 𝒞' := by
  refine ⟨progress.subset.trans h.subset, h.solvable.imp fun g hg => ⟨progress.keeps hg, hg.2⟩, ?_⟩
  by_cases done : ∀ g ∈ 𝒞.1, g • C = C'
  · exact .inl fun g hg => done g (progress.subset hg)
  · rw [pow_succ, mul_assoc]
    exact .inr ((Nat.mul_le_mul_left _ (two_mul_ncard_le progress.subset (mt progress.proper done))).trans
      (h.halved.resolve_left done))

private theorem OnCourse.finish (h : OnCourse C C' G (n ^ 2) 𝒞) : pick 𝒞.1 ∈ G ∧ pick 𝒞.1 • C = C' := by
  obtain ⟨g, hg, solves⟩ := h.solvable
  have mem := pick_mem ⟨g, hg⟩
  refine ⟨h.subset mem, h.halved.elim (· _ mem) fun few => ?_⟩
  have : 𝒞.1.ncard ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa only [mul_one] using few) (Nat.two_pow_pos _)
  rwa [(Set.ncard_le_one (Set.toFinite _)).1 this _ mem g hg]

/-- The probability of failure in two steps. -/
theorem pr_bind_le_add {X Y : Type} {μ : Law X} {f : X → Law Y} {P : X → Prop} {E : Y → Prop} {δ δ' : ℝ} (nonneg : 0 ≤ δ')
    (first : (μ.pr fun x => ¬P x) ≤ δ) (second : ∀ x, P x → (f x).pr E ≤ δ') : (μ.bind f).pr E ≤ δ + δ' :=
  (μ.ex_le_add_pr nonneg (fun x => (f x).pr_le_one E) fun x h => second x (not_not.1 h)).trans (by linarith)

/-- **The solver is right unless a round fails.** -/
theorem solveBy_correct {round : Coset n → Law (Coset n)} {I : TwoCodes F n} {δ : ℝ} (nonneg : 0 ≤ δ)
    (h : MakesProgress (.ofGenerator I.1) (.ofGenerator I.2) round δ) : 1 - n ^ 2 * δ ≤ (solveBy round I G).pr (I.IsAnswer G) := by
  rw [solveBy, Law.pr_map]
  by_cases solvable : (sending (G : Set (Perm (Fin n))) (LinearCode.ofGenerator I.1) (.ofGenerator I.2)).Nonempty
  · have onCourse (t) (le : t ≤ n ^ 2) : ((randomSteps (fun _ : Fin (n ^ 2) => round) ⟨G, isCoset_coe G⟩ t).pr fun 𝒞 =>
        ¬OnCourse (.ofGenerator I.1) (.ofGenerator I.2) G t 𝒞) ≤ t * δ := by
      induction t with
      | zero => classical simp [randomSteps, Law.pr_eq, OnCourse.start solvable]
      | succ t ih =>
        rw [randomSteps, dite_eq_left (by omega), Nat.cast_succ, add_one_mul]
        exact pr_bind_le_add nonneg (ih (by omega)) fun 𝒞 on => (Law.pr_mono _ fun _ => mt on.step).trans (h 𝒞 on.solvable)
    have last := onCourse _ le_rfl
    rw [Law.pr_not, Nat.cast_pow] at last
    refine (sub_le_comm.1 last).trans (Law.pr_mono _ fun 𝒞 on => ?_)
    rw [finalAnswer, ite_eq_left on.finish]
    exact on.finish.imp_right isEquivalence_iff.2
  · refine (sub_le_self _ (by positivity)).trans (Law.pr_eq_one_iff.2 fun 𝒞 _ => ?_).ge
    rw [finalAnswer, ite_eq_right (by exact fun h => solvable ⟨_, h⟩)]
    exact fun g hg h => solvable ⟨g, hg, isEquivalence_iff.1 h⟩

private theorem total_failure_le : (n : ℝ) ^ 2 * (4 / 2 ^ (3 * n)) ≤ 1 / 2 ^ n := by
  have : (2 * n : ℝ) ≤ 2 ^ n := mod_cast Nat.mul_le_pow (by decide) n
  calc (n : ℝ) ^ 2 * (4 / 2 ^ (3 * n)) = (2 * n) ^ 2 / (2 ^ n) ^ 3 := by rw [← pow_mul']; ring
    _ ≤ (2 ^ n) ^ 2 / (2 ^ n) ^ 3 := by gcongr
    _ = 1 / 2 ^ n := by field_simp

/-- There is room for a round that is drawn only approximately, as it must be with fair coins. -/
theorem solveBy_correct_of_close {round ideal : Coset n → Law (Coset n)} {I : TwoCodes F n}
    (close : ∀ 𝒞, Close (1 / 2 ^ (3 * n)) (round 𝒞) (ideal 𝒞))
    (h : MakesProgress (.ofGenerator I.1) (.ofGenerator I.2) ideal (2 / 2 ^ (3 * n))) :
    1 - 1 / 2 ^ n ≤ (solveBy round I G).pr (I.IsAnswer G) := by
  refine (sub_le_sub_left total_failure_le 1).trans (solveBy_correct (by positivity) fun 𝒞 solvable => ?_)
  refine ((close 𝒞).pr_le _).trans ((add_le_add (h 𝒞 solvable) le_rfl).trans ?_)
  rw [← add_div]
  gcongr
  norm_num

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {F : α → Type} [∀ a, Field (F a)] [∀ a, Coded (F a)]

@[ptime] theorem ptime_ofGenerator {M : ∀ a, Square (F a) (n a)} (hF : PField e F) (hM : PTime e M) :
    PTime e fun a => LinearCode.ofGenerator (M a) :=
  ptime_span hF hM.rows.listed hM.rows

@[ptime] theorem ptime_finalAnswer {I : ∀ a, TwoCodes (F a) (n a)} {G : ∀ a, Subgroup (Perm (Fin (n a)))} {𝒞 : ∀ a, Coset (n a)}
    (hF : PField e F) (hI : PTime e I) (hG : PTime e G) (h𝒞 : PTime e 𝒞) : PTime e fun a => finalAnswer (I a) (G a) (𝒞 a) := by
  have := ptime_smul_code hF h𝒞.subtypeVal.pick (ptime_ofGenerator hF hI.fst)
  unfold finalAnswer
  ptime

end WorstCaseEquivalence
