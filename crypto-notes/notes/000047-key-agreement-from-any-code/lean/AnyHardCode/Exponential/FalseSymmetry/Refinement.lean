import AnyHardCode.Exponential.FalseSymmetry.LocalMaps
import Shared.Complexity.PolyTime.Search.Graphs

/-! # Refinement

As in a test for graph isomorphism, the solver keeps deleting from its table the maps that do not extend. Whatever the
mask, this amounts to passing from the local symmetries of the code to their largest stable part (Lemma 11.5 of the
note `key-agreement-from-symmetric-actions`). -/

noncomputable section
namespace AnyHardCode
open Equiv Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}

/-- Hall's condition for a disjoint union of complete bipartite graphs. -/
theorem exists_matching_iff {N : Ω → Finset Ω} (equal : ∀ p p', ∀ q ∈ N p, q ∈ N p' → N p = N p') :
    (∃ ψ : Perm Ω, ∀ p, ψ p ∈ N p) ↔ ∀ p, #{p' | N p' = N p} ≤ #(N p) := by
  refine ⟨fun ⟨ψ, h⟩ p => card_le_card_of_injOn ψ (fun p' hp' => (mem_filter.1 hp').2 ▸ h p') ψ.injective.injOn, fun h => ?_⟩
  obtain ⟨ψ, injective, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 fun s => by
    rw [card_eq_sum_card_image N s, show s.biUnion N = (s.image N).biUnion id by simp [image_biUnion],
      card_biUnion (by grind [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left])]
    exact sum_le_sum <| forall_mem_image.2 fun p _ => (card_le_card (filter_subset_filter _ (subset_univ s))).trans (h p)
  exact ⟨.ofBijective ψ injective.bijective_of_finite, mem⟩

/-! ## The algorithm -/

/-- The possible images of `p` in the extensions of `R` that are in the table. -/
def imagesIn (T : Finset (FewPairs Ω k)) (R : Finset (Ω × Ω)) (p : Ω) : Finset Ω := {q | ∃ R' ∈ T, R ⊆ R'.1 ∧ (p, q) ∈ R'.1}

/-- Deletes each map of which some restriction does not extend. -/
def prune (T : Finset (FewPairs Ω k)) : Finset (FewPairs Ω k) :=
  {R ∈ T | ∀ R' ∈ T, R'.1 ⊆ R.1 → #R'.1 < k → ∀ p, #{p' | imagesIn T R'.1 p' = imagesIn T R'.1 p} ≤ #(imagesIn T R'.1 p)}

/-- Prunes until nothing changes. -/
def stabilize (T : Finset (FewPairs Ω k)) : Finset (FewPairs Ω k) := prune^[Fintype.card (FewPairs Ω k)] T

/-- The set of deleted maps only grows, so it comes to rest. -/
theorem prune_stabilize (T : Finset (FewPairs Ω k)) : prune (stabilize T) = stabilize T := by
  have deleted : Function.Semiconj compl prune fun D : Finset (FewPairs Ω k) => (prune Dᶜ)ᶜ := fun _ => by simp
  simpa [stabilize, ← deleted.iterate_right _ T] using
    Complexity.iterate_card_fixed (f := fun D => (prune Dᶜ)ᶜ) (fun _ => subset_compl_comm.1 (filter_subset _ _)) Tᶜ

/-! ## What it does to the local symmetries -/

namespace LocalMaps
variable {L : LocalMaps Ω} {F : Finset Ω} {ρ σ : Perm Ω}

/-- The maps of `L` all of whose restrictions to fewer than `k` points extend. -/
def extensible (k : ℕ) (L : LocalMaps Ω) : LocalMaps Ω where
  Holds F σ := L.Holds F σ ∧ ∀ E ⊆ F, #E < k → L.Extends E σ
  one F := ⟨L.one F, fun _ _ _ => ⟨1, fun _ _ => rfl, fun _ => L.one _⟩⟩
  div {F F' σ τ π} h h' sub := ⟨L.div h.1 h'.1 sub, fun E hE small => by
    have mem (p) : p ∈ E.image σ.symm ↔ σ p ∈ E := by simp [σ.symm_apply_eq]
    have inside : E.image σ.symm ⊆ F := fun p hp => (sub p (hE ((mem p).1 hp))).1
    obtain ⟨ψ, ψσ, hψ⟩ := h.2 _ inside (card_image_le.trans_lt small)
    obtain ⟨φ, φτ, hφ⟩ := h'.2 _ inside (card_image_le.trans_lt small)
    simp only [mem] at ψσ φτ
    refine ⟨ψ.symm.trans φ, σ.surjective.forall.2 fun p hp => ?_, ψ.surjective.forall.2 fun p => ?_⟩
    · rw [(sub p (hE hp)).2, ← ψσ p hp, ← φτ p hp]
      simp
    · refine L.div (hψ p) (hφ p) fun r hr => ⟨?_, by simp⟩
      rcases mem_insert.1 hr with eq | hr
      · simp [ψ.injective eq]
      · obtain ⟨r', eq⟩ := σ.surjective (ψ r)
        obtain rfl : r' = r := ψ.injective ((ψσ r' (eq ▸ hr)).trans eq)
        exact mem_insert_of_mem ((mem _).2 (eq ▸ hr))⟩

theorem mem_imagesIn_table (small : #F < k) {p q : Ω} :
    q ∈ imagesIn (L.table k ρ) (graphOn F fun p => ρ (σ p)) p ↔
      ∃ τ, L.Holds (insert p F) τ ∧ (∀ r ∈ F, τ r = σ r) ∧ ρ (τ p) = q := by
  simp only [imagesIn, mem_filter, mem_univ, true_and, mem_table]
  constructor
  · rintro ⟨R, ⟨F', τ, h, eq⟩, sub, mem⟩
    rw [eq, graphOn_subset] at sub
    rw [eq, mem_graphOn] at mem
    exact ⟨τ, h.restrict (by grind), fun r hr => ρ.injective (sub r hr).2.symm, mem.2⟩
  · rintro ⟨τ, h, agree, rfl⟩
    exact ⟨.of (insert p F) (fun p => ρ (τ p)) ((card_insert_le _ _).trans small), ⟨_, τ, h, rfl⟩,
      graphOn_subset.2 fun r hr => ⟨mem_insert_of_mem hr, by rw [agree r hr]⟩, by simp⟩

/-- The count in `prune` tests whether a map extends. -/
theorem extends_iff (ρ : Perm Ω) (small : #F < k) :
    L.Extends F σ ↔ let N := imagesIn (L.table k ρ) (graphOn F fun p => ρ (σ p)); ∀ p, #{p' | N p' = N p} ≤ #(N p) := by
  extract_lets N
  have mem {p q} : q ∈ N p ↔ _ := mem_imagesIn_table small
  have sub (p p' q) (h : q ∈ N p) (h' : q ∈ N p') : N p ⊆ N p' := fun q' h'' => by
    obtain ⟨τ, hτ, agree, rfl⟩ := mem.1 h
    obtain ⟨τ', hτ', agree', eq⟩ := mem.1 h'
    obtain ⟨τ'', hτ'', agree'', rfl⟩ := mem.1 h''
    have new : τ⁻¹ (τ' p') = p := τ.symm_apply_eq.2 (ρ.injective eq)
    have old (r) (hr : r ∈ F) : τ⁻¹ (τ' r) = r := τ.symm_apply_eq.2 (by rw [agree r hr, agree' r hr])
    have into : ∀ r ∈ insert p' F, τ⁻¹ (τ' r) ∈ insert p F := by grind
    have back := hτ'.comp (hτ.inv (F' := (insert p F).image τ) fun r => τ.injective.mem_finset_image.1)
      fun r hr => mem_image.2 ⟨_, into r hr, τ.apply_symm_apply _⟩
    exact mem.2 ⟨_, back.comp hτ'' into, fun r hr => (congrArg τ'' (old r hr)).trans (agree'' r hr),
      congrArg (fun r => ρ (τ'' r)) new⟩
  rw [← exists_matching_iff fun p p' q h h' => Subset.antisymm (sub p p' q h h') (sub p' p q h' h)]
  refine ⟨fun ⟨ψ, agree, h⟩ => ⟨ρ * ψ, fun p => mem.2 ⟨ψ, h p, agree, rfl⟩⟩, fun ⟨ψ, h⟩ => ?_⟩
  choose τ holds agree eq using fun p => mem.1 (h p)
  have value (p) : (ρ⁻¹ * ψ) p = τ p p := ρ.symm_apply_eq.2 (eq p).symm
  exact ⟨ρ⁻¹ * ψ, fun p hp => (value p).trans (agree p p hp), fun p => (holds p).restrict (by grind)⟩

theorem prune_table (L : LocalMaps Ω) (ρ : Perm Ω) : prune (L.table k ρ) = (L.extensible k).table k ρ := by
  ext R
  rw [prune, mem_filter, mem_table, mem_table]
  constructor
  · rintro ⟨⟨F, σ, h, eq⟩, test⟩
    refine ⟨F, σ, ⟨h, fun E sub small => (extends_iff ρ small).2 ?_⟩, eq⟩
    exact test (.of E (fun p => ρ (σ p)) small.le) (mem_table.2 ⟨E, σ, h.restrict fun p hp => ⟨sub hp, rfl⟩, rfl⟩)
      (eq ▸ graphOn_subset.2 fun p hp => ⟨sub hp, rfl⟩) (by simpa)
  · rintro ⟨F, σ, h, eq⟩
    refine ⟨⟨F, σ, h.1, eq⟩, fun R' hR' sub small => ?_⟩
    obtain ⟨E, τ, -, eq'⟩ := mem_table.1 hR'
    rw [eq, eq', graphOn_subset] at sub
    rw [eq', card_graphOn] at small
    rw [eq', graphOn_eq.2 ⟨rfl, fun p hp => (sub p hp).2⟩]
    exact (extends_iff ρ small).1 (h.2 E (fun p hp => (sub p hp).1) small)

/-- **Refinement.** The algorithm passes to a stable part of `L`, which does not depend on the mask and loses no global
symmetry. -/
theorem exists_stable (k : ℕ) (L : LocalMaps Ω) :
    ∃ L' ≤ L, L'.Stable k ∧ (∀ σ, L.Contains σ → L'.Contains σ) ∧ ∀ ρ, stabilize (L.table k ρ) = L'.table k ρ := by
  have steps (j : ℕ) : ∃ L' ≤ L, (∀ σ, L.Contains σ → L'.Contains σ) ∧ ∀ ρ, prune^[j] (L.table k ρ) = L'.table k ρ := by
    induction j with
    | zero => exact ⟨L, le_rfl, fun _ h => h, fun _ => rfl⟩
    | succ j ih =>
      obtain ⟨L', le, keeps, eq⟩ := ih
      exact ⟨L'.extensible k, fun _ _ h => le h.1,
        fun σ h F => ⟨keeps σ h F, fun _ _ _ => ⟨σ, fun _ _ => rfl, fun _ => keeps σ h _⟩⟩,
        fun ρ => by rw [Function.iterate_succ_apply', eq, prune_table]⟩
  obtain ⟨L', le, keeps, eq⟩ := steps (Fintype.card (FewPairs Ω k))
  refine ⟨L', le, fun F σ h small => ?_, keeps, eq⟩
  let R : FewPairs Ω k := .of F σ small.le
  have mem : R ∈ L'.table k 1 := mem_table.2 ⟨F, σ, h, rfl⟩
  have kept : R ∈ prune (L'.table k 1) := by rwa [← eq, ← stabilize, prune_stabilize, stabilize, eq]
  exact (extends_iff 1 small).2 ((mem_filter.1 kept).2 R mem Subset.rfl (by simpa [R]))

end LocalMaps
end AnyHardCode
