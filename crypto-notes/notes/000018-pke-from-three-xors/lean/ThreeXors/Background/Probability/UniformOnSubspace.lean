import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.Prob.Indist
import Foundations.Prob.Triangular
import Foundations.Extra

/-! # Uniform elements of a subspace

Lemma 12.12(a) and the second half of (b). The distribution `unifOn V` is the paper's U(V). Its main property is that it
absorbs anything added to it from V (`unifOn_map_add`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

variable {α β : Type}

/-- Two experiments have the same distribution if they coincide on an event of probability 1. -/
theorem _root_.Pke.Law.bind_congr_of_pr {μ : Law α} {E : α → Prop} (sure : μ.pr E = 1) {f g : α → Law β}
    (h : ∀ a, E a → f a = g a) [Finite β] : μ.bind f = μ.bind g := Law.ext_pr fun b => by
  have := Close.of_bad μ (bad := fun a => ¬E a) (fun a ha => h a (not_not.1 ha)) (· = b)
  rwa [Law.pr_not, sure, sub_self, abs_nonpos_iff, sub_eq_zero] at this

section Subspace
variable {M : Type} [AddCommGroup M] [Module F2 M] [Finite M] (V : Submodule F2 M)

/-- The distribution of a uniform element of the subspace V. -/
noncomputable def unifOn : Law M := law (Subtype.val : V → M)

variable {V}

/-- An additive map sends a uniform element to a uniform element of its image (Lemma 12.12(a)). -/
theorem law_eq_unifOn {Ω : Type} [AddGroup Ω] [Finite Ω] (f : Ω →+ M) (h : ∀ y, y ∈ V ↔ ∃ ω, f ω = y) :
    law f = unifOn V :=
  law_eq_of_range_eq f V.subtype.toAddMonoidHom (AddSubgroup.ext fun y => by simp [h])

/-- A uniform element of V absorbs any fixed element of V that is added to it. -/
theorem unifOn_map_add {v : M} (hv : v ∈ V) : ((unifOn V).map fun y => y + v) = unifOn V :=
  law_comp (law_add_right (⟨v, hv⟩ : V)) Subtype.val

/-- What is done with a uniform element of V matters only on V. -/
theorem unifOn_bind_congr {f g : M → Law β} (h : ∀ v ∈ V, f v = g v) : (unifOn V).bind f = (unifOn V).bind g :=
  Law.bind_congr (unif V) fun v => h v v.2

/-- Independent uniform elements of subspaces form a uniform element of their product. -/
theorem unifOn_pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module F2 (M i)]
    [∀ i, Finite (M i)] (V : ∀ i, Submodule F2 (M i)) :
    (law fun (v : ∀ i, V i) i => (v i : M i)) = unifOn (Submodule.pi Set.univ V) :=
  law_eq_unifOn (AddMonoidHom.mk' (fun (v : ∀ i, V i) i => (v i : M i)) fun _ _ => rfl) fun y =>
    ⟨fun h => ⟨fun i => ⟨y i, h i trivial⟩, rfl⟩, fun ⟨v, e⟩ i _ => e ▸ (v i).2⟩

end Subspace

end Pke.Keys
