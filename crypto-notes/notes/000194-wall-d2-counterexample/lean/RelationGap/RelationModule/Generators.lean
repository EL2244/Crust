import RelationGap.Background.Groups.ExponentSums

/-!
# Generating a relation module

Two facts about the relation module H/[H,H] of any presentation, one for each half of Proposition 3.3.
-/

open scoped commutatorElement

namespace RelationGap.RelationModule

open Submodule

variable {Γ S J : Type} [Group Γ]

theorem of_surjective {H : Subgroup Γ} [H.Normal] : Function.Surjective (of : H → RelationModule H) :=
  QuotientGroup.mk_surjective

/-- If H is the normal closure of the elements `r j` together with [H,H], then their classes generate the module. -/
theorem span_eq_top {H : Subgroup Γ} [H.Normal] (r : J → H)
    (h : ∀ M : Subgroup Γ, M.Normal → (∀ j, ↑(r j) ∈ M) → (∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ ∈ M) → H ≤ M) :
    span (MonoidAlgebra ℤ (Γ ⧸ H)) (Set.range fun j => of (r j)) = ⊤ := by
  set V := span (MonoidAlgebra ℤ (Γ ⧸ H)) (Set.range fun j => of (r j))
  let M : Subgroup Γ :=
    { carrier := {g | ∃ hg : g ∈ H, of ⟨g, hg⟩ ∈ V}
      one_mem' := ⟨H.one_mem, V.zero_mem⟩
      mul_mem' := fun ⟨hx, x⟩ ⟨hy, y⟩ => ⟨H.mul_mem hx hy, V.add_mem x y⟩
      inv_mem' := fun ⟨hx, x⟩ => ⟨H.inv_mem hx, V.neg_mem x⟩ }
  have normal : M.Normal := ⟨fun x ⟨hx, mem⟩ g =>
    ⟨‹H.Normal›.conj_mem x hx g, smul_of g ⟨x, hx⟩ ▸ V.smul_mem _ mem⟩⟩
  have commutators (x y : H) : of ⁅x, y⁆ ∈ V := by
    rw [show of ⁅x, y⁆ = 0 from show of x + of y + -of x + -of y = 0 by abel]
    exact V.zero_mem
  have : H ≤ M := h M normal (fun j => ⟨(r j).2, subset_span ⟨j, rfl⟩⟩) fun x hx y hy =>
    ⟨⁅(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)⁆.2, commutators ⟨x, hx⟩ ⟨y, hy⟩⟩
  exact eq_top_iff'.2 (of_surjective.forall.2 fun x => (this x.2).2)

variable {H : Subgroup (FreeGroup S)} [H.Normal]

/-- Exponent sums make sense on the relation module. -/
theorem exists_exponentSum : ∃ e : RelationModule H →+ S →₀ ℤ, ∀ r, e (of r) = exponentSum r.1 := by
  let f : H →* Multiplicative (S →₀ ℤ) := .mk' (fun r => .ofAdd (exponentSum r.1)) fun x y => exponentSum_mul x.1 y.1
  exact ⟨(Abelianization.lift f).toAdditiveLeft, fun _ => rfl⟩

/-- Conjugation does not change exponent sums. So if H has `k` elements with independent exponent sums, then the module
needs `k` generators. -/
theorem le_card_generators {k n : ℕ} {r : Fin k → FreeGroup S} (hr : ∀ j, r j ∈ H)
    (independent : IndependentModPrimes r) {s : Fin n → RelationModule H}
    (hs : span (MonoidAlgebra ℤ (FreeGroup S ⧸ H)) (Set.range s) = ⊤) : k ≤ n := by
  obtain ⟨e, he⟩ := exists_exponentSum (H := H)
  let V := span ℤ (Set.range fun i => e (s i))
  have smul_mem (x : MonoidAlgebra ℤ (FreeGroup S ⧸ H)) (w : H) (hw : e (of w) ∈ V) : e (x • of w) ∈ V := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      rw [smul_of]
      simpa [he] using hw
    | add x y hx hy => simpa [add_smul] using V.add_mem hx hy
    | smul c x hx =>
      have : e ((c • x) • of w) = c • e (x • of w) := map_zsmul (e.comp ((smulAddHom _ _).flip (of w))) c x
      exact this ▸ V.smul_mem c hx
  have mem (m : RelationModule H) : e m ∈ V := by
    induction hs.ge (mem_top (x := m)) using span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact subset_span ⟨i, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => simpa using V.add_mem hx hy
    | smul x m _ hm => obtain ⟨w, rfl⟩ := of_surjective m; exact smul_mem x w hm
  have : LinearIndependent ℤ fun j => (⟨exponentSum (r j), he ⟨_, hr j⟩ ▸ mem _⟩ : V) :=
    .of_comp V.subtype (linearIndependent_iff.2 fun _ => independent.eq_zero)
  have _ : Module.Finite ℤ V := .span_of_finite ℤ (Set.finite_range _)
  simpa using this.fintype_card_le_finrank.trans (finrank_range_le_card _)

end RelationGap.RelationModule
