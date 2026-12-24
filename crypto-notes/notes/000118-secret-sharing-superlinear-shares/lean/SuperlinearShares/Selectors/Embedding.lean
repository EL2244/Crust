import SuperlinearShares.Statements
import SuperlinearShares.Selectors.HardTable
import SuperlinearShares.Selectors.Tables

/-!
# Building a table into an access structure

If an access structure rules as a table does on the selected coalitions, then each of its schemes follows the table.
-/

noncomputable section

namespace SuperlinearShares

open Finset Party

variable {P R K : Type} {m n N d : ℕ} {δ ε γ Λ : ℝ}

/-! ## Errors as advantages: equation (9.2) -/

namespace Scheme.Realizes

variable {σ : Scheme P Bool} {Γ : AccessStructure P} {A : Finset P}

theorem le_advantage (h : σ.Realizes Γ δ ε) (hA : Γ.Authorized A) :
    1 - 2 * δ ≤ advantage σ.law σ.secret (σ.view A) := by
  obtain ⟨g, errs⟩ := h.correctness A hA
  rw [Law.pr_not] at errs
  unfold advantage
  linarith [σ.law.pr_le_guessProb σ.secret (σ.view A) g]

theorem advantage_le (h : σ.Realizes Γ δ ε) (hA : ¬Γ.Authorized A) : advantage σ.law σ.secret (σ.view A) ≤ ε := by
  obtain ⟨g, best⟩ := exists_eq_advantage σ.law σ.secret (σ.view A)
  have bounded (x) := abs_le.1 (abs_sign (g x)).le
  have close := (le_abs_self _).trans <| (statDist_le_iff.1 (h.privacy A hA)).symm.abs_ex_sub_le_mul
    (fun x => (bounded x).1) fun x => (bounded x).2
  rw [← best, ← σ.law.ex_ex_cond σ.secret fun s ω => sign (g (σ.view A ω)) * sign s, h.uniform, ex_unif_bool,
    Law.ex_mul_const, Law.ex_mul_const, sign_true, sign_false]
  simp only [viewGiven, Law.ex_map] at close
  linarith

end Scheme.Realizes

/-- An access structure needs long shares if, with the help of a fixed set `C`, its selected coalitions are authorized
according to a hard table. -/
theorem HardTable.needsInTotal {f : Finset (Fin (2 * m)) → Bool} (hard : HardTable d f γ Λ) (hγ : 0 ≤ γ)
    {Γ : AccessStructure (Fin n)} (e : Party m (2 * m) ↪ Fin n) (C : Finset (Fin n))
    (rules : ∀ (a b : Fin m) Z, #Z = (a + b).val + d → (Γ.Authorized ((coalition a b Z).image e ∪ C) ↔ f Z)) :
    NeedsInTotal Γ γ Λ := by
  intro δ ε hδ hε gap σ realizes
  let σ' : Scheme (Party m (2 * m)) Bool := ⟨σ.law, σ.secret, fun v => σ.share (e v)⟩
  have follows : σ'.FollowsTable (σ.view C) d f γ := by
    refine ⟨ε + γ / 2, ⟨by linarith, by linarith⟩, fun a b Z size => ?_⟩
    have same : advantage σ'.law σ'.secret (fun ω => (σ'.view (coalition a b Z) ω, σ.view C ω)) =
        advantage σ.law σ.secret (σ.view ((coalition a b Z).image e ∪ C)) :=
      advantage_congr σ.law _ _ _ fun ω ω' => by
        rw [Prod.mk.injEq, σ'.view_eq_iff, σ.view_eq_iff, σ.view_eq_iff, forall_mem_union, forall_mem_image]
    rw [same]
    cases accepted : f Z
    · rw [sign_false]
      linarith [realizes.advantage_le (mt (rules a b Z size).1 (by simp [accepted]))]
    · rw [sign_true]
      linarith [realizes.le_advantage ((rules a b Z size).2 accepted)]
  calc Λ ≤ ∑ v, σ.shareEntropy (e v) := hard σ' _ follows
    _ = ∑ v ∈ univ.map e, σ.shareEntropy v := (sum_map _ _ _).symm
    _ ≤ ∑ v, σ.shareEntropy v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.entropy_nonneg _

theorem NeedsInTotal.mono {Γ : AccessStructure (Fin n)} {Λ' : ℝ} (h : NeedsInTotal Γ γ Λ) (le : Λ' ≤ Λ) :
    NeedsInTotal Γ γ Λ' := fun δ ε hδ hε gap σ realizes => le.trans (h δ ε hδ hε gap σ realizes)

/-! ## The tables of different sizes do not interfere -/

@[simp] theorem p_mem_coalition {a a' b : Fin m} {Z : Finset (Fin N)} : p a' ∈ coalition a b Z ↔ a' = a := by
  simp [coalition, selectors]

@[simp] theorem q_mem_coalition {a b b' : Fin m} {Z : Finset (Fin N)} : q b' ∈ coalition a b Z ↔ b' ≠ b := by
  simp [coalition, selectors]

@[simp] theorem y_mem_coalition {a b : Fin m} {Z : Finset (Fin N)} {j : Fin N} : y j ∈ coalition a b Z ↔ j ∈ Z := by
  simp [coalition, selectors]

theorem coalition_subset_iff {a b : Fin m} {Z : Finset (Fin N)} {A : Finset (Party m N)} :
    coalition a b Z ⊆ A ↔ p a ∈ A ∧ (∀ b' ≠ b, q b' ∈ A) ∧ ∀ j ∈ Z, y j ∈ A := by
  simp [subset_iff]

/-- **Lemma 10.4 (a).** -/
theorem tableStructure_authorized_iff {f : Finset (Fin (2 * m)) → Bool} {a b : Fin m} {Z : Finset (Fin (2 * m))}
    (size : #Z = (a + b).val + d) : (tableStructure m d f).Authorized (coalition a b Z) ↔ f Z := by
  refine ⟨fun ⟨a', b', Z', size', accepted, sub⟩ => ?_, fun accepted => ⟨a, b, Z, size, accepted, subset_rfl⟩⟩
  simp only [coalition_subset_iff, p_mem_coalition, q_mem_coalition, y_mem_coalition] at sub
  obtain ⟨rfl, hq, hy⟩ := sub
  obtain rfl : b = b' := by_contra fun ne => hq b ne rfl
  rwa [← eq_of_subset_of_card_le hy (by omega)]

/-- The access structure `Γ`, with its parties renamed by `e` and with redundant parties added. -/
def AccessStructure.pad [Fintype R] [DecidableEq P] (Γ : AccessStructure R) (e : R → P) : AccessStructure P where
  Authorized A := Γ.Authorized {v | e v ∈ A}
  mono _ _ sub := Γ.mono fun v => by simpa using @sub (e v)
  not_empty := by simpa using Γ.not_empty

end SuperlinearShares
