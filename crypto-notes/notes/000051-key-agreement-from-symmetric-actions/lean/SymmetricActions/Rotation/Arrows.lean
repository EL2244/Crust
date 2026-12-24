import SymmetricActions.Calculus.Rules
import SymmetricActions.Rotation.Model

/-! # Deriving claims from claims (Section 10.3)

Symmetries can be inverted and multiplied, and they send any point somewhere. -/

noncomputable section
namespace SymmetricActions
open Equiv Complexity Formula

section
variable {n : ℕ} {F : Finset (Fin n)} {g : Perm (Fin n)}

/-- Some symmetry agrees with `g` on `F`, and maps further points as `π` says. The paper writes `⟨g; π⟩`. -/
def arrow (F : Finset (Fin n)) (g : Perm (Fin n)) (π : Claim n) : Formula n := claim (agrees g F ∪ π)

/-- The permutations that move only points of `F`. -/
def inside (F : Finset (Fin n)) : Subgroup (Perm (Fin n)) := fixingSubgroup _ (F : Set (Fin n))ᶜ

theorem mem_inside : g ∈ inside F ↔ ∀ p ∉ F, g p = p := mem_fixingSubgroup_iff _

theorem still_eq_agrees (F : Finset (Fin n)) : still F = agrees 1 F := Finset.map_eq_image ..

theorem Give.restrict {A : Formula n} {π π' : Claim n} (h : π' ⊆ π) : Give A (arrow F g π) (arrow F g π') :=
  .widen (Finset.union_subset_union subset_rfl h)

end

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {n : α → ℕ} {A : ∀ a, Formula (n a)} {F E : ∀ a, Finset (Fin (n a))}
  {g g' : ∀ a, Perm (Fin (n a))} {π π' τ : ∀ a, Claim (n a)}

@[ptime] theorem ptime_still (h : PTime e E) : PTime e fun a => still (E a) := by
  simp only [still_eq_agrees, agrees, Perm.one_apply]
  ptime

@[ptime] theorem ptime_arrow (hF : PTime e F) (hg : PTime e g) (hπ : PTime e π) :
    PTime e fun a => arrow (F a) (g a) (π a) := by
  unfold arrow
  ptime

namespace Derives

theorem one (hA : PTime e A) (same : ∀ a p q, (p, q) ∈ τ a → p = q) (hF : PTime e F := by writable) (hτ : PTime e τ := by writable) :
    Derives e A fun a => arrow (F a) 1 (τ a) :=
  step hA (ptime_claim (((ptime_still hF).congr fun _ => (still_eq_agrees _).symm).union hτ)) fun a => .identity fun p q h =>
    (Finset.mem_union.1 h).elim (fun h => (mem_agrees.1 h).2) (same a p q)

theorem quotient (h : Derives e A fun a => arrow (F a) (g a) (π a)) (h' : Derives e A fun a => arrow (F a) (g' a) (π' a))
    (small : ∀ a, g a ∈ inside (F a)) (sub : ∀ a p q, (p, q) ∈ τ a → ∃ o, (o, p) ∈ π a ∧ (o, q) ∈ π' a)
    (explicit : PTime e fun a => arrow (F a) (g' a * (g a)⁻¹) (τ a) := by writable) :
    Derives e A fun a => arrow (F a) (g' a * (g a)⁻¹) (τ a) := by
  refine (h.and h').trans (step (h.and h').target explicit fun a => .quotient fun p q mem => ?_)
  simp only [Finset.mem_union, mem_agrees] at mem ⊢
  obtain ⟨hp, rfl⟩ | mem := mem
  · have : (g a)⁻¹ p ∈ F a := orbit_fixingSubgroup_compl_subset _ _ hp ⟨⟨_, inv_mem (small a)⟩, rfl⟩
    exact ⟨_, .inl ⟨this, (g a).apply_symm_apply p⟩, .inl ⟨this, rfl⟩⟩
  · exact (sub a p q mem).imp fun _ => And.imp .inr .inr

theorem inv (h : Derives e A fun a => arrow (F a) (g a) (π a)) (small : ∀ a, g a ∈ inside (F a))
    (sub : ∀ a p q, (p, q) ∈ τ a → (q, p) ∈ π a) (hF : PTime e F := by writable) (hg : PTime e g := by writable)
    (hτ : PTime e τ := by writable) : Derives e A fun a => arrow (F a) (g a)⁻¹ (τ a) :=
  h.quotient (one (τ := fun a => still ((τ a).image fun x => x.2)) h.source (by simp) hF (by writable)) small
    (fun a p q mem => ⟨q, sub a p q mem, Finset.mem_diag.2 ⟨Finset.mem_image_of_mem _ mem, rfl⟩⟩) (ptime_arrow hF hg.permInv hτ)

theorem mul (h' : Derives e A fun a => arrow (F a) (g' a) (π' a)) (h : Derives e A fun a => arrow (F a) (g a) (π a))
    (small : ∀ a, g a ∈ inside (F a)) (sub : ∀ a p q, (p, q) ∈ τ a → ∃ o, (p, o) ∈ π a ∧ (o, q) ∈ π' a)
    (hF : PTime e F := by writable) (hg : PTime e g := by writable) (hπ : PTime e π := by writable)
    (explicit : PTime e fun a => arrow (F a) (g' a * g a) (τ a) := by writable) :
    Derives e A fun a => arrow (F a) (g' a * g a) (τ a) :=
  (h.inv (τ := fun a => (π a).image fun x => (x.2, x.1)) small (by grind) hF hg (by writable)).quotient h'
    (fun a => inv_mem (small a)) (fun a p q mem => (sub a p q mem).imp fun _ => And.imp_left (Finset.mem_image_of_mem _)) explicit

/-- Two symmetries that map some points in the same way have a quotient that holds these points still. -/
theorem collision {B : ∀ a, Formula (n a)} {γ : ∀ a, Perm (Fin (n a))} (hA : PTime e A) (hB : PTime e B) (hF : PTime e F)
    (hγ : PTime e γ) (hg : PTime e g) (hg' : PTime e g') (hπ : PTime e π) (domain : ∀ a, (π a).image Prod.fst = E a)
    (small : ∀ a, γ a * g a ∈ inside (F a)) (small' : ∀ a, γ a * g' a ∈ inside (F a)) :
    Derives e (fun a => (A a ⋏ arrow (F a) (γ a * g a) (π a)) ⋏ B a ⋏ arrow (F a) (γ a * g' a) (π a)) fun a =>
      A a ⋏ arrow (F a) ((g' a)⁻¹ * g a) (still (E a)) := by
  have : Derives e (fun a => (A a ⋏ arrow (F a) (γ a * g a) (π a)) ⋏ B a ⋏ arrow (F a) (γ a * g' a) (π a)) fun a =>
      arrow (F a) ((γ a * g' a)⁻¹ * (γ a * g a)) (still ((π a).image fun x => x.1)) :=
    .mul (π := π) (.inv (π := π) (τ := fun a => (π a).image fun x => (x.2, x.1)) (.entails fun _ => Entails.right.trans .right)
      small' (by grind)) (.entails fun _ => Entails.left.trans .right) small fun a p q mem => by
        obtain ⟨source, rfl : p = q⟩ := Finset.mem_diag.1 mem
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 source
        exact ⟨x.2, hx, Finset.mem_image_of_mem _ hx⟩
  exact .and (.entails (fun _ => Entails.left.trans .left) this.source hA)
    (this.congr (fun _ => rfl) fun a => by rw [domain, mul_inv_rev, mul_assoc, inv_mul_cancel_left])

theorem commutator {E' : ∀ a, Finset (Fin (n a))} (h : Derives e A fun a => arrow (F a) (g a) (still (E a)))
    (h' : Derives e A fun a => arrow (F a) (g' a) (still (E' a))) (small : ∀ a, g a ∈ inside (F a))
    (small' : ∀ a, g' a ∈ inside (F a)) (sub : ∀ a, E a ⊆ E' a) (hF : PTime e F := by writable) (hg : PTime e g := by writable)
    (hg' : PTime e g' := by writable) (hE : PTime e E := by writable) (hE' : PTime e E' := by writable) :
    Derives e A fun a => arrow (F a) ((g a)⁻¹ * (g' a)⁻¹ * g a * g' a) (still (E a)) :=
  have inv := h.inv (τ := fun a => still (E a)) small (by simp)
  have inv' := h'.inv (τ := fun a => still (E a)) small' (by simp only [Finset.mem_diag]; grind)
  ((inv.mul (τ := fun a => still (E a)) inv' (fun a => inv_mem (small' a)) (by simp +contextual)).mul
    (τ := fun a => still (E a)) h small (by simp +contextual)).mul h' small' (by simp only [Finset.mem_diag]; grind)

theorem extend {v : ∀ a, Fin (n a)} (h : Derives e A fun a => arrow (F a) (g a) (π a)) (hn : PTime e n) (hv : PTime e v) :
    Derives e A fun a => ⋁ p, arrow (F a) (g a) (insert (v a, p) (π a)) := by
  have this {ρ : ∀ a, Claim (n a)} (hρ : PTime e ρ) : Derives e (fun a => claim (ρ a)) fun a => ⋁ p, claim (insert (v a, p) (ρ a)) :=
    step (by writable) (by writable) fun _ => .extend _ _
  simpa only [arrow, Finset.union_insert] using h.trans (this (ptime_of_claim h.target))

end Derives

/-- The sets `E a` consist of a constant number of points, each computed in polynomial time. -/
inductive Few (e : α → Tree) {n : α → ℕ} : (∀ a, Finset (Fin (n a))) → Prop
  | empty : Few e fun _ => ∅
  | insert {v : ∀ a, Fin (n a)} {E} : PTime e v → Few e E → Few e fun a => insert (v a) (E a)

theorem Few.ptime (h : Few e E) : PTime e E := by induction h <;> ptime

theorem Few.pull (h : Few e E) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Few e' fun a => E (φ a) := by
  induction h with
  | empty => exact .empty
  | insert hv _ ih => exact .insert (hv.pull φ hφ) ih

theorem Few.image {point : ∀ a, ℕ → Fin (n a)} (h : ∀ i, PTime e (point · i)) (S : Finset ℕ) :
    Few e fun a => S.image (point a) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.image_empty] using Few.empty
  | insert i S _ ih => simpa only [Finset.image_insert] using ih.insert (h i)

/-- A symmetry maps a few points in one of polynomially many ways. -/
theorem Few.exists_images (few : Few e E) (hn : PTime e n) (hF : PTime e F) (hg : PTime e g) (hπ : PTime e π) :
    ∃ X : ∀ a, Finset (Claim (n a)), PTime e X ∧ (∀ a, ∀ τ ∈ X a, π a ⊆ τ ∧ τ.image Prod.fst = (π a).image Prod.fst ∪ E a) ∧
      Derives e (fun a => arrow (F a) (g a) (π a)) fun a => ⋁ τ : X a, arrow (F a) (g a) τ := by
  induction few with
  | empty => exact ⟨fun a => {π a}, by writable, by simp, .entails fun a => .any ⟨π a, Finset.mem_singleton_self _⟩ .rfl⟩
  | @insert v E hv _ ih =>
    obtain ⟨X, hX, total, h⟩ := ih
    obtain ⟨X', hX', mem⟩ : ∃ X' : ∀ a, Finset (Claim (n a)), PTime e X' ∧
      ∀ a τ', τ' ∈ X' a ↔ ∃ τ ∈ X a, ∃ p, Insert.insert (v a, p) τ = τ' :=
      ⟨fun a => (X a).biUnion fun τ => Finset.univ.image fun p => Insert.insert (v a, p) τ, by writable, by simp⟩
    refine ⟨X', hX', fun a τ' h => ?_, h.trans (.any_elim (by writable) (by writable) ?_)⟩
    · obtain ⟨τ, hτ, p, rfl⟩ := (mem a τ').1 h
      exact ⟨(total a τ hτ).1.trans (Finset.subset_insert ..), by rw [Finset.image_insert, (total a τ hτ).2, Finset.union_insert]⟩
    · exact .weaken (.extend (.refl (by writable)) hn.weaken hv.weaken)
        fun p => .cases fun q => .any ⟨_, (mem _ _).2 ⟨_, p.2.2, q, rfl⟩⟩ .rfl

end SymmetricActions
