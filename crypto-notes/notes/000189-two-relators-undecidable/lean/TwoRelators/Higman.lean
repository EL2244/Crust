import Shared.Complexity.Computability.Partrec
import TwoRelators.Groups.Enumerable
import TwoRelators.Higman.Machines
import TwoRelators.Higman.Relators

/-!
# Higman's embedding theorem and his universal group

A group with countably many generators and an enumerable set of relators embeds in a finitely presented group. Of the theory
of HNN extensions, the proof uses only that the base embeds.

* `Higman/Rules`: two stable letters enforce a rule of the form "if `α δ = 1`, then `β δ = 1`".
* `Higman/Tests`: such rules can compute with the statements "`γ ∈ S`", written as relations `[t^γ, k] = 1`.
* `Higman/Machines`: they can compute every enumerable set `S`.
* `Higman/Relators`: the relations `[t^γ, k] = 1` can be traded for the relations `γ = 1`.

Here we pass to countably many generators and apply the theorem to the free product of all finitely presented groups.
-/

namespace TwoRelators

open Function Subgroup Complexity Monoid.Coprod
open FreeGroup (evalWord invRev)
open Group (IsFinitelyPresented)

namespace Higman

variable {α Γ P : Type} [Group Γ] [Group P]

/-- **Higman's theorem for finitely many generators.** An enumerable set of relators is imposable. -/
theorem imposable_of_isEnumerable [IsFinitelyPresented Γ] [Fintype α] [Coded α] [Nonempty α] (x : α → Γ)
    {R : Set (List (α × Bool))} (hR : IsEnumerable R) (empty : [] ∈ R) : Imposable (normalClosure (evalWord x '' R)) :=
  (testable_of_isEnumerable _ hR).imposable ⟨[], empty, rfl⟩

/-- The commutators `[t^γ, k]` can take any values `g γ`, in a group that contains the given one. -/
theorem exists_test_eq (g : Γ → P) :
    ∃ (H : Type) (_ : Group H) (j : P →* H) (μ : WithLetters Γ →* H), Injective j ∧ ∀ γ, μ (test γ) = j (g γ) := by
  classical
  -- In `P ≀ ℤ`, the constant `g γ` is the commutator of `n ↦ (g γ)ⁿ` with the shift.
  let W := WreathProduct P (Multiplicative ℤ) (Multiplicative ℤ)
  let const : P →* W := SemidirectProduct.inl.comp (Pi.constMonoidHom _ P)
  let powers (γ : Γ) : W := .inl fun n => g γ ^ n.toAdd
  let shift : W := .inr (.ofAdd 1)
  have key (γ : Γ) : comm (powers γ) shift = const (g γ) := by
    rw [comm, inl_conj_inr, ← map_inv, ← map_mul]
    exact congrArg SemidirectProduct.inl (funext fun n => by simp [add_comm (1 : ℤ), zpow_add_one])
  refine ⟨WreathProduct W Γ Γ, inferInstance, SemidirectProduct.inl.comp ((MonoidHom.mulSingle _ 1).comp const),
    assign SemidirectProduct.inr (.inl powers) (.inl (Pi.mulSingle 1 shift)), fun p q h => ?_, fun γ => ?_⟩
  · simpa [const] using congrArg (fun w => (w.left 1).left 1) h
  · rw [test, map_comm, map_conj, assign_t, assign_inl, assign_k, inl_conj_inr, ← map_comm]
    refine congrArg SemidirectProduct.inl (funext fun y => ?_)
    show comm (powers (γ * y)) (Pi.mulSingle (M := fun _ => W) 1 shift y) = _
    by_cases h : y = 1 <;> simp [h, key]

/-- The generator `c` of `ℤ`, and the letters `t` and `k`. -/
def threeLetters : Fin 3 → WithLetters (Multiplicative ℤ) := ![inl (.ofAdd 1), t, k]

/-- The word `[t^(cⁿ), k]`. -/
def spelledTest (n : ℕ) : Word 3 :=
  let moved : Word 3 := invRev (.replicate n (0, true)) ++ [(1, true)] ++ .replicate n (0, true)
  invRev moved ++ [(2, false)] ++ moved ++ [(2, true)]

theorem evalWord_spelledTest (n : ℕ) : evalWord threeLetters (spelledTest n) = test (.ofAdd (n : ℤ)) := by
  have : evalWord threeLetters (.replicate n (0, true)) = inl (.ofAdd (n : ℤ)) := by
    simp [evalWord, threeLetters, ← map_pow, ← ofAdd_nsmul]
  simp only [spelledTest, FreeGroup.evalWord_append, FreeGroup.evalWord_invRev, this]
  simp [threeLetters, test, comm, conj, mul_assoc]

/-- Countably many generators can be spelled in three letters in such a way that, whatever relations are imposed on the
generators, no others follow. -/
theorem exists_spelling (α : Type) [Coded α] [hα : Listable α] :
    ∃ (φ : FreeGroup α →* WithLetters (Multiplicative ℤ)) (spell : List (α × Bool) → Word 3),
      TuringComputable spell ∧ spell [] = [] ∧ (∀ w, evalWord threeLetters (spell w) = φ (.mk w)) ∧
      ∀ N : Subgroup (FreeGroup α), N.Normal → (normalClosure (φ '' N)).comap φ = N := by
  obtain ⟨u, hu, onto⟩ := hα
  obtain ⟨index, hindex, inverse⟩ := IsDecidable.exists_computable (q := fun a n => u n = a) (by computable) onto
  let φ := FreeGroup.lift fun a => test (Multiplicative.ofAdd (index a : ℤ))
  refine ⟨φ, fun w => w.flatMap fun l => cond l.2 (spelledTest (index l.1)) (invRev (spelledTest (index l.1))),
    by simp only [spelledTest, invRev]; computable, rfl, fun w => ?_, fun N _ => ?_⟩
  · induction w with
    | nil => rfl
    | cons l w ih => obtain ⟨a, _ | _⟩ := l <;> simp_all [φ, evalWord_spelledTest]
  · obtain ⟨H, _, j, μ, hj, hμ⟩ := exists_test_eq fun n : Multiplicative ℤ => QuotientGroup.mk' N (.of (u n.toAdd.toNat))
    have square : μ.comp φ = j.comp (QuotientGroup.mk' N) := FreeGroup.ext_hom _ _ fun a => by simp [φ, hμ, inverse]
    have kernel (x) : φ x ∈ μ.ker ↔ x ∈ N := by
      rw [MonoidHom.mem_ker, ← μ.comp_apply, square, j.comp_apply, map_eq_one_iff j hj]
      exact QuotientGroup.eq_one_iff x
    exact le_antisymm
      (fun x hx => (kernel x).1 (normalClosure_le_normal (Set.image_subset_iff.2 fun y => (kernel y).2) hx))
      fun x hx => subset_normalClosure ⟨x, hx, rfl⟩

end Higman

open Higman in
/-- **Higman's embedding theorem.** A recursively presented group embeds in a finitely presented group. -/
theorem higman_embedding {α : Type} [Coded α] [Listable α] {R : Set (List (α × Bool))} (hR : IsEnumerable R) :
    ∃ (Z : Type) (_ : Group Z), IsFinitelyPresented Z ∧ Embeds (PresentedGroup (FreeGroup.mk '' R)) Z := by
  obtain ⟨φ, spell, computable, empty, value, faithful⟩ := exists_spelling α
  let N := normalClosure (FreeGroup.mk '' R)
  have := imposable_of_isEnumerable threeLetters (R := spell '' (FreeGroup.mk ⁻¹' N))
    (isEnumerable_image (isEnumerable_consequences hR) computable) ⟨[], one_mem N, empty⟩
  rw [Set.image_image, funext value, ← Set.image_image φ, Set.image_preimage_eq _ FreeGroup.mk_surjective] at this
  exact Imposable.embeds (N := N) (faithful N inferInstance ▸ this.comap φ)

/-- The same for the generators `0, 1, 2, …` and Mathlib's recursively enumerable sets. -/
theorem higman_embedding_of_rePred {R : Set (List (ℕ × Bool))} (hR : REPred (· ∈ R)) :
    ∃ (Z : Type) (_ : Group Z), IsFinitelyPresented Z ∧ Embeds (PresentedGroup (FreeGroup.mk '' R)) Z :=
  higman_embedding (rePred_iff_isEnumerable.1 hR)

/-- **Higman's universal group.** Some finitely presented group contains all the others. -/
theorem higman_universal : ∃ (U : Type) (_ : Group U), IsFinitelyPresented U ∧
    ∀ (G : Type) [Group G] [IsFinitelyPresented G], Embeds G U := by
  -- Every finite list `L` of relators is given generators `(L, 0), (L, 1), …` of its own.
  let all : Set (List ((List (List (ℕ × Bool)) × ℕ) × Bool)) :=
    (fun p => p.2.map fun l => ((p.1, l.1), l.2)) '' {p : List (List (ℕ × Bool)) × List (ℕ × Bool) | p.2 ∈ p.1}
  obtain ⟨U, _, hU, embeds⟩ := higman_embedding (R := all)
    (Higman.isEnumerable_image (IsDecidable.isEnumerable (by computable)) (by computable))
  refine ⟨U, _, hU, fun G _ _ => ?_⟩
  obtain ⟨k, R, ⟨e⟩⟩ := exists_equiv_presented G
  refine .trans (.of_equiv e) (.trans ?_ embeds)
  -- The group `Presented R` is a retract of the free product.
  let L := R.map Word.numbered
  have inside (r) (hr : r ∈ R) : evalWord (G := PresentedGroup (FreeGroup.mk '' all)) (fun i => .of (L, i.val)) r = 1 := by
    simpa [PresentedGroup.mk_eq_lift, evalWord, Word.numbered, comp_def] using
      PresentedGroup.one_of_mem (rels := FreeGroup.mk '' all)
        ⟨_, ⟨(L, r.numbered), List.mem_map_of_mem hr, rfl⟩, rfl⟩
  let back (a : List (List (ℕ × Bool)) × ℕ) : Presented R := if h : a.1 = L ∧ a.2 < k then .of ⟨a.2, h.2⟩ else 1
  have retraction : ∀ r ∈ FreeGroup.mk '' all, FreeGroup.lift back r = 1 := by
    rintro _ ⟨_, ⟨⟨L', r⟩, hr : r ∈ L', rfl⟩, rfl⟩
    obtain rfl | other := eq_or_ne L' L
    · obtain ⟨r, relator, rfl⟩ := List.mem_map.1 hr
      simpa [back, evalWord, Word.numbered, comp_def] using Presented.relator relator
    · simp [back, evalWord, comp_def, other]
  have inverse : (PresentedGroup.toGroup retraction).comp (Presented.toGroup inside) = .id _ :=
    PresentedGroup.ext (by simp [back])
  exact ⟨Presented.toGroup inside, LeftInverse.injective (DFunLike.congr_fun inverse)⟩

end TwoRelators
