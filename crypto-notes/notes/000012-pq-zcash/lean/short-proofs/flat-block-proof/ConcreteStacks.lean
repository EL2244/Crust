import Statements
/-! Towers at the 45 entries, over fields that exist. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FlatBlock
open PolyMultLevels FoldTowerTests BlockRowFolds Proofs

lemma Proofs.Le.complete {O : Type} {π π' : Proto O} (h : Le π π') {g : O → Prop} :
    π'.Complete g → π.Complete g := by
  induction h with
  | done o => exact id
  | send _ ih => exact fun ⟨m, k⟩ => ⟨m, ih m k⟩
  | coin _ _ ih => exact fun k c => ih c (k c)

lemma Proofs.Le.labels {O : Type} {π π' : Proto O} (h : Le π π') {e : ℝ≥0} : Labels e π' → Labels e π := by
  induction h with
  | done o => exact id
  | send _ ih => exact fun k m => ih m (k m)
  | coin h _ ih => exact fun k => ⟨h.trans k.1, k.2.1, fun c => ih c (k.2.2 c)⟩

/-- Over fields with 2^32 and 2^128 elements, each entry has a tower in the sense of tower_sound. It is the listed
stack with labels no larger, no label exceeds 2^(24 - lam) with lam ≥ 133, it rejects the claim 0 = 1 off its bad
sets, and it accepts every table after a true claim. -/
theorem towers_exist : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F),
    Fintype.card B = 2 ^ 32 ∧ Fintype.card F = 2 ^ 128 ∧ ∀ e ∈ entries, 133 ≤ e.2.lam ∧
      ∃ (X : Type) (s₀ s : Stage F X), Tower B F X s₀ ∧ Listed B F e.2.lam X s e.1 e.2 ∧ StageLe s₀ s ∧
      (∀ cl, Labels (ground e.2.lam 24) cl → Labels (ground e.2.lam 24) (s₀ cl)) ∧
      (s₀ (.done (True, 0, 1))).RBR (fun o => ¬ o.1) ∧
      ∀ cl φ, Proto.Complete (fun c => c.1 ∧ c.2.1 φ = c.2.2) cl → (s₀ cl).Complete fun o => o.1 := by
  obtain ⟨B, F, i1, i2, i3, i4, i5, hB, hF⟩ := BlockRowProofs.fields_exist
  refine ⟨B, F, i1, i2, i3, i4, i5, hB, hF, fun e he => ⟨?_, ?_⟩⟩
  · exact (last_levels_hold e.2 (FlatBlock.entries_count.2.2 ▸ List.mem_map_of_mem he)).shape.2.2.2.2.2.2.2.2.2.1
  obtain ⟨X, s, a, b⟩ := FlatBlock.entry_exists hB hF he
  obtain ⟨s₀, t, l⟩ := tower hB hF a
  exact ⟨X, s₀, s, t, a, l, fun cl k => (l _ _ (Le.rfl cl)).labels (FlatBlock.listed_labels hF a cl k),
    (tower_sound t (.done (True, 0, 1)) (fun _ => False) fun _ _ _ => zero_ne_one).mono
      fun o h k => (h k).elim fun _ h => h.2,
    fun cl φ k => (l _ _ (Le.rfl cl)).complete (b cl φ k)⟩
end FlatBlock
#print axioms FlatBlock.towers_exist
