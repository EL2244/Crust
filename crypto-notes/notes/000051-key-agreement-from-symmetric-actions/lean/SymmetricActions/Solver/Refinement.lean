import SymmetricActions.Solver.Matching
import SymmetricActions.Classes.Sortable

/-! # Refinement (Lemma 11.5)

The solver keeps a table of the small partial maps from the points of `x` to those of `x'` that may still be part of a
solution, and strikes out those that cannot be extended to all points at once. The paper refines an equivalence on the tuples
of both objects. Here only the maps from the first object to the second are kept. Any one solution `h` turns them into
maps from the first object to itself, and it is there that they are analyzed. -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset

variable {n k : ℕ}

/-! ## The algorithm -/

/-- The pairs by which the partial map `ρ` can be extended within the table. -/
def extensions (T : Finset (Claim n)) (ρ : Claim n) : Finset (Fin n × Fin n) :=
  {z | (∀ y ∈ ρ, y.1 = z.1 ↔ y.2 = z.2) ∧ insert z ρ ∈ T}

/-- Keeps a map if the extensions of each of its small restrictions contain a permutation. -/
def prune (k : ℕ) (T : Finset (Claim n)) : Finset (Claim n) :=
  {ρ ∈ T | ∀ ρ' ∈ T, ρ' ⊆ ρ → #ρ' < k → ∀ p, (p, matching (extensions T ρ') p) ∈ extensions T ρ'}

/-- Prunes until nothing changes. -/
def refinement (k : ℕ) (T : Finset (Claim n)) : Finset (Claim n) := (prune k)^[#T] T

/-! ## Groupoids of partial maps -/

/-- A set of partial maps, each given as the restriction of a permutation to a set. -/
abbrev PartialMaps (n : ℕ) : Type := Finset (Fin n) → Perm (Fin n) → Prop

/-- All the properties of `LocalSymmetries` except extension. -/
structure IsGroupoid (k : ℕ) (H : PartialMaps n) : Prop where
  card_le {F σ} : H F σ → #F ≤ k
  one {F} : #F ≤ k → H F 1
  restrict {F F' σ σ'} : H F σ → F' ⊆ F → (∀ p ∈ F', σ' p = σ p) → H F' σ'
  inv {F G σ} : H F σ → (∀ p, σ p ∈ G → p ∈ F) → H G σ⁻¹
  mul {F G σ τ} : H F σ → H G τ → (∀ p ∈ F, σ p ∈ G) → H F (τ * σ)

/-- The map can be extended to each point, in such a way that the new values form a permutation. -/
def Extends (H : PartialMaps n) (F : Finset (Fin n)) (σ : Perm (Fin n)) : Prop :=
  ∃ ψ : Perm (Fin n), (∀ p ∈ F, ψ p = σ p) ∧ ∀ p, H (insert p F) ψ

/-- The maps all of whose small restrictions extend form a groupoid again. -/
theorem IsGroupoid.extendable {H : PartialMaps n} (hH : IsGroupoid k H) :
    IsGroupoid k fun F σ => H F σ ∧ ∀ F' ⊆ F, #F' < k → Extends H F' σ where
  card_le h := hH.card_le h.1
  one le := ⟨hH.one le, fun F' _ lt => ⟨1, fun _ _ => rfl, fun p => hH.one ((card_insert_le _ _).trans lt)⟩⟩
  restrict h sub eq := ⟨hH.restrict h.1 sub eq, fun G hG lt =>
    let ⟨ψ, agree, holds⟩ := h.2 G (hG.trans sub) lt
    ⟨ψ, fun p hp => (agree p hp).trans (eq p (hG hp)).symm, holds⟩⟩
  inv {F G σ} h onto := ⟨hH.inv h.1 onto, fun G' hG lt => by
    have mem (p) : p ∈ G'.image ⇑σ⁻¹ ↔ σ p ∈ G' :=
      mem_image.trans ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun hp => ⟨_, hp, by simp⟩⟩
    obtain ⟨ψ, agree, holds⟩ := h.2 (G'.image ⇑σ⁻¹) (fun p hp => onto p (hG ((mem p).1 hp))) (card_image_le.trans_lt lt)
    have back (q) (hq : q ∈ G') : ψ⁻¹ q = σ⁻¹ q :=
      ψ.injective (by rw [agree _ (mem_image_of_mem _ hq)]; simp)
    refine ⟨ψ⁻¹, back, fun q => hH.inv (holds (ψ⁻¹ q)) fun p hp => ?_⟩
    rcases mem_insert.1 hp with rfl | hp
    · simp
    · exact mem_insert_of_mem (mem_image.2 ⟨_, hp, by rw [← back _ hp]; simp⟩)⟩
  mul {F G σ τ} h h' into := ⟨hH.mul h.1 h'.1 into, fun F' hF lt => by
    obtain ⟨ψ, agree, holds⟩ := h.2 F' hF lt
    obtain ⟨ψ', agree', holds'⟩ :=
      h'.2 (F'.image σ) (image_subset_iff.2 fun p hp => into p (hF hp)) (card_image_le.trans_lt lt)
    refine ⟨ψ' * ψ, fun p hp => ?_, fun q => hH.mul (holds q) (holds' (ψ q)) fun p hp => ?_⟩
    · rw [Perm.mul_apply, agree p hp, agree' _ (mem_image_of_mem _ hp), Perm.mul_apply]
    · rcases mem_insert.1 hp with rfl | hp
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (agree p hp ▸ mem_image_of_mem _ hp)⟩

/-! ## What the algorithm computes -/

/-- The table as it is seen from the first object, through the solution `h`. -/
def view (h : Perm (Fin n)) (T : Finset (Claim n)) : PartialMaps n := fun F σ => agrees (h * σ) F ∈ T

variable {h σ : Perm (Fin n)} {T : Finset (Claim n)} {F : Finset (Fin n)}

theorem card_agrees (g : Perm (Fin n)) (F : Finset (Fin n)) : #(agrees g F) = #F :=
  card_image_of_injective _ fun _ _ eq => congrArg Prod.fst eq

theorem mem_extensions {p q : Fin n} : (p, h q) ∈ extensions T (agrees (h * σ) F) ↔
    ∃ τ : Perm (Fin n), (∀ a ∈ F, τ a = σ a) ∧ τ p = q ∧ view h T (insert p F) τ := by
  have graph (τ : Perm (Fin n)) (agree : ∀ a ∈ F, τ a = σ a) (eq : τ p = q) :
      agrees (h * τ) (insert p F) = insert (p, h q) (agrees (h * σ) F) := by
    ext ⟨a, b⟩
    simp only [mem_agrees, mem_insert, Prod.mk.injEq, Perm.mul_apply]
    grind
  have oneToOne : (∀ y ∈ agrees (h * σ) F, y.1 = p ↔ y.2 = h q) ↔ ∀ a ∈ F, a = p ↔ σ a = q := by
    simp only [agrees, forall_mem_image, Perm.mul_apply, h.injective.eq_iff]
  simp only [extensions, mem_filter, mem_univ, true_and, oneToOne, view]
  constructor
  · rintro ⟨fresh, mem⟩
    have agree (a) (ha : a ∈ F) : (swap (σ p) q * σ) a = σ a := by
      have := fresh a ha
      simp only [Perm.mul_apply, swap_apply_def, σ.injective.eq_iff]
      grind
    exact ⟨_, agree, by simp, by rwa [graph _ agree (by simp)]⟩
  · rintro ⟨τ, agree, eq, mem⟩
    exact ⟨fun a ha => by rw [← agree a ha, ← eq, τ.injective.eq_iff], graph τ agree eq ▸ mem⟩

theorem pairsClasses_extensions (hT : IsGroupoid k (view h T)) : PairsClasses (extensions T (agrees (h * σ) F)) := by
  intro p p' q q'
  obtain ⟨q, rfl⟩ := h.surjective q
  obtain ⟨q', rfl⟩ := h.surjective q'
  simp only [mem_extensions]
  rintro ⟨τ₁, agree₁, eq₁, holds₁⟩ ⟨τ₂, agree₂, eq₂, holds₂⟩ ⟨τ₃, agree₃, eq₃, holds₃⟩
  have fixes (a) (ha : a ∈ F) : (τ₂⁻¹ * τ₁) a = a := by rw [Perm.mul_apply, agree₁ a ha, ← agree₂ a ha]; simp
  have sends : (τ₂⁻¹ * τ₁) p = p' := by rw [Perm.mul_apply, eq₁, ← eq₂]; simp
  have into (a) (ha : a ∈ insert p F) : (τ₂⁻¹ * τ₁) a ∈ insert p' F := by grind
  have back : view h T ((insert p' F).image τ₂) τ₂⁻¹ := hT.inv holds₂ fun a => τ₂.injective.mem_finset_image.1
  refine ⟨τ₃ * (τ₂⁻¹ * τ₁), fun a ha => ?_, ?_,
    hT.mul (hT.mul holds₁ back fun a ha => mem_image.2 ⟨_, into a ha, by simp⟩) holds₃ into⟩
  · rw [Perm.mul_apply, fixes a ha, agree₃ a ha]
  · rw [Perm.mul_apply, sends, eq₃]

/-- The greedy matching decides whether a map extends. -/
theorem matched_iff_extends (hT : IsGroupoid k (view h T)) :
    (∀ p, (p, matching (extensions T (agrees (h * σ) F)) p) ∈ extensions T (agrees (h * σ) F)) ↔
      Extends (view h T) F σ := by
  refine ⟨fun matched => ?_, fun ⟨ψ, agree, holds⟩ =>
    (pairsClasses_extensions hT).matching_mem (h * ψ) fun p => mem_extensions.2 ⟨ψ, agree, rfl, holds p⟩⟩
  obtain ⟨ψ, eq⟩ : ∃ ψ, matching (extensions T (agrees (h * σ) F)) = h * ψ := ⟨_, (mul_inv_cancel_left h _).symm⟩
  simp only [eq, Perm.mul_apply, mem_extensions] at matched
  choose τ agree sends holds using matched
  have onF (p) (hp : p ∈ F) : ψ p = σ p := (sends p).symm.trans (agree p p hp)
  exact ⟨ψ, onF, fun p => hT.restrict (holds p) (Subset.refl _) (by grind)⟩

/-- One round of pruning keeps exactly the maps whose small restrictions extend. -/
theorem view_prune (hT : IsGroupoid k (view h T)) :
    view h (prune k T) = fun F σ => view h T F σ ∧ ∀ F' ⊆ F, #F' < k → Extends (view h T) F' σ := by
  ext F σ
  refine mem_filter.trans (and_congr_right fun holds => ⟨fun all F' sub lt => ?_, fun all ρ _ sub lt => ?_⟩)
  · exact (matched_iff_extends hT).1
      (all _ (hT.restrict holds sub fun _ _ => rfl) (image_subset_image sub) (by rwa [card_agrees]))
  · obtain ⟨F', sub', rfl⟩ := subset_image_iff.1 sub
    exact (matched_iff_extends hT).2 (all F' sub' (card_agrees _ F' ▸ lt))

/-- `L` is the largest stable system among the maps `H`: in the paper's words, the coarsest stable equivalence. -/
structure IsCoarsest (H : PartialMaps n) (L : LocalSymmetries (Fin n) k) : Prop where
  sound : ∀ F σ, L.Holds F σ → H F σ
  complete : ∀ L' : LocalSymmetries (Fin n) k, (∀ F σ, L'.Holds F σ → H F σ) → ∀ F σ, L'.Holds F σ → L.Holds F σ

/-- **Refinement computes the coarsest stable equivalence.** -/
theorem exists_isCoarsest (hT : IsGroupoid k (view h T)) :
    ∃ L : LocalSymmetries (Fin n) k, IsCoarsest (view h T) L ∧ IsGroupoid k L.Holds ∧
      L.Holds = view h (refinement k T) := by
  have rounds (i : ℕ) : IsGroupoid k (view h ((prune k)^[i] T)) ∧ (prune k)^[i] T ⊆ T ∧
      ∀ L' : LocalSymmetries (Fin n) k, (∀ F σ, L'.Holds F σ → view h T F σ) →
        ∀ F σ, L'.Holds F σ → view h ((prune k)^[i] T) F σ := by
    induction i with
    | zero => exact ⟨hT, Subset.refl _, fun _ le => le⟩
    | succ i ih =>
      obtain ⟨groupoid, sub, keeps⟩ := ih
      rw [Function.iterate_succ_apply', view_prune groupoid]
      refine ⟨groupoid.extendable, (filter_subset _ _).trans sub, fun L' le F σ holds =>
        ⟨keeps L' le F σ holds, fun F' hF lt => ?_⟩⟩
      obtain ⟨ψ, agree, ext⟩ := L'.extend (L'.restrict holds hF fun _ _ => rfl) lt
      exact ⟨ψ, agree, fun p => keeps L' le _ _ (ext p)⟩
  obtain ⟨groupoid, sub, keeps⟩ := rounds #T
  have rests := view_prune groupoid
  rw [iterate_rests_of_subset (f := prune k) fun _ => filter_subset _ _] at rests
  exact ⟨{ Holds := view h (refinement k T)
           card_le := groupoid.card_le
           one := groupoid.one
           restrict := groupoid.restrict
           inv := fun holds => groupoid.inv holds fun _ => (Equiv.injective _).mem_finset_image.1
           mul := fun holds holds' => groupoid.mul holds holds' fun _ => mem_image_of_mem _
           extend := fun {F σ} holds => ((congrFun₂ rests F σ).mp holds).2 F (Subset.refl _) },
    ⟨fun _ _ holds => sub holds, keeps⟩, groupoid, rfl⟩

end SymmetricActions.Solver
