import MappingClasses.Curves.Punctured
import MappingClasses.Closed.Pushing.Bridge

/-!
# The mapping class group

`Definitions` speaks only of lifts and of isotopy between them. Here we check that the isotopy classes form a group, in
which "conjugate" and "periodic" have their usual meanings. The groups of a closed surface and of the same surface with
one puncture fit into Birman's exact sequence.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

variable {S : Surface} {γ φ ψ : Perm Cusp}

namespace Surface

/-- The lifts of all homeomorphisms of `S`. -/
def maps (S : Surface) : Subgroup (Perm Cusp) where
  carrier := {φ | IsLift S.T S.T φ}
  one_mem' := .one _
  mul_mem' := IsLift.mul
  inv_mem' := IsLift.inv

private theorem isotopic_one (hφ : IsLift S.T S.T φ) :
    S.Isotopic φ 1 ↔ if S.closed then S.T.act φ ∈ S.T.pi else φ ∈ S.T.deck := by
  cases closed : S.closed
  · simpa using isotopic_of_punctured closed hφ (.one _)
  · simpa using isotopic_iff_act_mem (φ := φ) (ψ := 1) closed hφ

/-- The lifts of the homeomorphisms that are isotopic to the identity. -/
def trivialMaps (S : Surface) : Subgroup S.maps where
  carrier := {φ | S.Isotopic φ.1 1}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' {φ ψ} hφ hψ := by
    refine (isotopic_one (IsLift.mul φ.2 ψ.2)).2 ?_
    have h := And.intro ((isotopic_one φ.2).1 hφ) ((isotopic_one ψ.2).1 hψ)
    split_ifs at h ⊢ with closed
    · have := isClosed closed
      exact act_mul φ.2 ψ.2 ▸ mul_mem h.1 h.2
    · exact mul_mem h.1 h.2
  inv_mem' {φ} hφ := by
    refine (isotopic_one (IsLift.inv φ.2)).2 ?_
    have h := (isotopic_one φ.2).1 hφ
    split_ifs at h ⊢ with closed
    · have := isClosed closed
      exact act_inv φ.2 ▸ inv_mem h
    · exact inv_mem h

instance : S.trivialMaps.Normal where
  conj_mem φ hφ ψ := by
    refine (isotopic_one (IsLift.conj ψ.2 φ.2)).2 ?_
    have h := (isotopic_one φ.2).1 hφ
    split_ifs at h ⊢ with closed
    · have := isClosed closed
      exact IsLift.act_conj_mem_pi ψ.2 φ.2 h
    · exact IsLift.conj_mem ψ.2 h

/-- The mapping class group. -/
abbrev Mod (S : Surface) : Type := S.maps ⧸ S.trivialMaps

/-- The class that a lift represents. -/
def classOf (S : Surface) (hφ : IsLift S.T S.T φ) : S.Mod := QuotientGroup.mk ⟨φ, hφ⟩

/-- The surface with its vertices removed. -/
abbrev punctured (S : Surface) : Surface := ⟨S.T, false, nofun⟩

end Surface

namespace Sanity

open Surface

/-- Two lifts represent the same class exactly if they are `Isotopic`. -/
theorem classOf_eq_iff (hφ : IsLift S.T S.T φ) (hψ : IsLift S.T S.T ψ) :
    S.classOf hφ = S.classOf hψ ↔ S.Isotopic φ ψ := by
  rw [classOf, classOf, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  rfl

/-- Two classes of one surface are `Conjugate` exactly if they are conjugate in its mapping class group. -/
theorem conjugate_iff_isConj (hφ : IsLift S.T S.T φ) (hψ : IsLift S.T S.T ψ) :
    Conjugate ⟨S, φ, hφ⟩ ⟨S, ψ, hψ⟩ ↔ IsConj (S.classOf hφ) (S.classOf hψ) := by
  rw [isConj_iff, QuotientGroup.exists_mk]
  exact ⟨fun ⟨_, χ, hχ, same⟩ => ⟨⟨χ, hχ⟩, (classOf_eq_iff (hχ.conj hφ) hψ).2 same⟩,
    fun ⟨χ, same⟩ => ⟨rfl, χ.1, χ.2, (classOf_eq_iff (IsLift.conj χ.2 hφ) hψ).1 same⟩⟩

/-- A class is periodic exactly if it has finite order in the mapping class group. -/
theorem isPeriodic_iff_isOfFinOrder (f : MappingClass) : f.IsPeriodic ↔ IsOfFinOrder (f.S.classOf f.isLift) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun n => and_congr_right' (classOf_eq_iff (f.isLift.pow n) (.one _)).symm

/-! ## Filling in the puncture -/

theorem isotopic_of_mem (h : φ * ψ⁻¹ ∈ S.T.deck) : S.Isotopic φ ψ :=
  ⟨_, h, fun _ _ => by rw [mul_inv_cancel]; exact one_mem _⟩

private theorem classOf_punctured (hφ : IsLift S.T S.T φ) (hψ : IsLift S.T S.T ψ) :
    S.punctured.classOf hφ = S.punctured.classOf hψ ↔ φ * ψ⁻¹ ∈ S.T.deck :=
  (classOf_eq_iff (S := S.punctured) hφ hψ).trans (isotopic_of_punctured rfl hφ hψ)

/-- The forgetful map, which fills in the puncture if `S` is closed. -/
def forget (S : Surface) : S.punctured.Mod →* S.Mod :=
  QuotientGroup.map _ _ (.id S.maps) fun φ h =>
    isotopic_of_mem (S := S) ((isotopic_of_punctured (S := S.punctured) rfl φ.2 (.one _)).1 h)

/-- **Birman's exact sequence** `1 → π₁(S) → Mod(S − point) → Mod(S) → 1`. -/
theorem birman_exact_sequence (closed : S.closed) : ∃ push : S.T.deck →* S.punctured.Mod,
    (∀ γ, push γ = 1 ↔ γ.1 ∈ S.contractible) ∧ push.range = (forget S).ker ∧ Function.Surjective (forget S) := by
  have := isClosed closed
  have lift (γ : S.T.deck) := (isPush_pushLift γ.2).isLift
  have same {φ ψ} (hφ : IsLift S.T S.T φ) (hψ : IsLift S.T S.T ψ) :=
    (classOf_punctured hφ hψ).trans (act_eq_act_iff hφ hψ).symm
  refine ⟨.mk' (fun γ => S.punctured.classOf (lift γ)) fun γ δ => ?_, fun γ => ?_, Subgroup.ext fun g => ?_,
    fun g => QuotientGroup.induction_on g fun φ => ⟨S.punctured.classOf φ.2, rfl⟩⟩
  · exact (same _ ((lift γ).mul (lift δ))).2 ((push_mul γ.2 δ.2).trans (act_mul (lift γ) (lift δ)).symm)
  · rw [contractible_eq closed, ← push_eq_one_iff γ.2, ← act_one]
    exact same _ (.one _)
  · obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    refine .trans ?_ ((classOf_eq_iff (S := S) φ.2 (.one _)).trans (isotopic_iff_act_mem closed φ.2)).symm
    rw [mem_pi_iff]
    exact ⟨fun ⟨γ, eq⟩ => ⟨γ.1, γ.2, (same _ φ.2).1 eq⟩, fun ⟨γ, mem, eq⟩ => ⟨⟨γ, mem⟩, (same _ φ.2).2 eq⟩⟩

/-- Filling in the puncture makes a difference. Some map, namely a push of the vertex around a curve, is isotopic to the
identity on the closed surface but not on the punctured one. -/
theorem exists_push (closed : S.closed) : ∃ φ, IsLift S.T S.T φ ∧ S.Isotopic φ 1 ∧ ¬ S.punctured.Isotopic φ 1 := by
  have := isClosed closed
  have x : S.T.Circle := default
  obtain ⟨φ, hφ, -, eq⟩ := mem_mod_iff.1 x.push_mem_mod
  refine ⟨φ, hφ, (isotopic_one hφ).2 (by simpa [closed, eq] using x.push_mem_pi), fun trivial => x.rev_ne ?_⟩
  have one : x.push = 1 := eq ▸ act_of_mem ((isotopic_one (S := S.punctured) hφ).1 trivial)
  exact Circle.push_injective (by rw [x.push_rev, one, inv_one])

end Sanity

end MappingClasses
