import Garbling.Separation.Redrawing
import Garbling.Separation.Strings

/-! # The hash is one-way, given any `K` facts (Step 1 of Lemma 7.4) -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Function

variable {α : Type} {F : Format} {mode : Mode} {s : Finset Query} {κ K h : ℕ}

/-- The hash, on strings of `κ` bits. -/
def hashOf (H : Table) (v : Word κ) : Word κ := toWord κ (H (.hash (List.ofFn v)))

theorem local_hashOf (v : Word κ) : Local F (hashOf · v) (2 * κ + 8) := by
  have := ((local_oracle (F := F) (.hash (List.ofFn v))).map (toWord κ)).mono (n := 2 * κ + 8)
    (by simp only [Query.length, List.length_ofFn]; omega)
  simpa only [oracle_hash, hashOf] using this

/-- The hash of a secret point looks like a random string, even to a test that knows the point. -/
theorem forget_point (mem : ∀ v : Word κ, .hash (List.ofFn v) ∈ s) {B : Word κ → Table → Law α}
    (cheap : ∀ y, RandomLocal F (B y) h) (test : Word κ → α → Prop) :
    Dominated F (tableOn mode s) K (fun H => (unif _).ex fun v => (B (hashOf H v) H).pr (test v))
      fun H => ((unif _).ex fun y => (unif _).ex fun v => (B y H).pr (test v)) + (K + 1 + h) * (1 / 2 ^ κ) := by
  refine Dominated.forget (c := fun v H => hashOf H v) (c' := fun y _ => y) cheap test
    (fun v => reversible_update (mem v) (entry_hash _ List.length_ofFn))
    (fun H y q => pr_word_le le_rfl fun v w hv hw => ?_) (by simp) (by simp [hashOf])
  have same (v : Word κ) (ne : update H (.hash (List.ofFn v)) (.word y) q ≠ H q) : q = .hash (List.ofFn v) :=
    by_contra fun h => ne (update_of_ne h _ _)
  exact List.ofFn_injective (Query.hash.inj ((same v hv).symm.trans (same w hw)))

/-- An adversary that outputs a preimage of its challenge, or gives up, almost always gives up. -/
theorem inverts_dominated (mem : ∀ v : Word κ, .hash (List.ofFn v) ∈ s) {B : Word κ → Table → Law (Option (Word κ))}
    (cheap : ∀ y, RandomLocal F (B y) h) (honest : ∀ y H v, some v ∈ (B y H).support → hashOf H v = y) :
    Dominated F (tableOn mode s) K (fun H => (unif _).ex fun v => (B (hashOf H v) H).pr (· ≠ none))
      fun _ => (2 * K + 2 * h + 3) / 2 ^ κ := by
  -- Finding some preimage of a random string is as likely as finding the very point that was hashed.
  have count (H : Table) : ((unif _).ex fun y => (B y H).pr (· ≠ none)) ≤
      (unif _).ex fun v => (B (hashOf H v) H).pr (· = some v) := by
    simp only [ex_unif]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc _ ≤ ∑ y, ∑ v, (B y H).pr (· = some v) := Finset.sum_le_sum fun y _ =>
          le_trans (Law.pr_mono _ fun o => Option.ne_none_iff_exists'.1) (Law.pr_exists_le _ _)
      _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_eq_single _
          (fun y _ ne => Law.pr_eq_zero_iff.2 fun o mem eq => ne (honest y H v (eq ▸ mem)).symm) (by simp))
  -- And the adversary knows nothing about that point.
  have blind (H : Table) (y) : ((unif (Word κ)).ex fun v => (B y H).pr (· = some v)) ≤ 1 / 2 ^ κ := by
    rw [← Law.pr_prod' (B y H) (unif (Word κ)) fun p => p.1 = some p.2, Law.pr_prod]
    exact Law.ex_le_const _ fun o => pr_word_le le_rfl fun v w hv hw => Option.some.inj (hv.symm.trans hw)
  refine ((forget_point mem cheap fun _ => (· ≠ none)).trans (.of_le fun H _ => ?_)).trans
    (((forget_point mem cheap fun v => (· = some v)).add_const ((K + 1 + h) * (1 / 2 ^ κ))).trans
      (.of_le fun H _ => ?_))
  · simp only [Law.ex_const]; linarith [count H]
  · refine le_trans (add_le_add (add_le_add (Law.ex_le_const _ (blind H)) le_rfl) le_rfl) (le_of_eq ?_)
    ring

end Garbling.Separation
