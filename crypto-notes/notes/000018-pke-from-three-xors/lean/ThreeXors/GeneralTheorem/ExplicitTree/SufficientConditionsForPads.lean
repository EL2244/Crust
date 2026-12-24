import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.Pads.TwoPartDecomposition.TwoPartFormCriterion

/-! # The conditions for pads, in the working definitions

Propositions 18.25 and 18.26 are proved with finite sets, subspaces and distributions. This file carries them over to
their statements with lists and predicates. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.BiasedNoise.Node Pke.LocalGenerators ThreeXors.Split

/-- The advantage 2^u ε is the same as a rational and as a real number. -/
theorem loss_cast (u : ℕ) (ε : ℚ) : ((((2 ^ u : ℕ) : ℚ) * ε : ℚ) : ℝ) = 2 ^ u * (ε : ℝ) := by push_cast; rfl

/-- A rule (Definition 18.16) with finite sets is a rule with predicates. -/
theorem rule_of {n T : ℕ} {R G : Finset (Fin n)} {D : Fin T → V n → Finset (Fin n)} (h : IsRule R G D) :
    Generic.Rule (· ∈ R) (· ∈ G) fun l x i => i ∈ D l x :=
  ⟨fun l x x' e => congrArg (fun (S : Finset (Fin n)) i => i ∈ S) (h.reads l x x' e), fun l x _ hi => h.subset l x hi,
    fun l l' x _ a b => by_contra fun ne => disjoint_left.1 (h.disjoint x l l' ne) a b⟩

/-- A form in the sense of `Generic.Form` is a sum of products of blind tables in the ring of tables. -/
theorem form_of {n T Λ : ℕ} {D : Fin T → V n → Finset (Fin n)} {f : Table (Fin n)}
    (h : Generic.Form (fun l x i => i ∈ D l x) Λ f) :
    ∃ φ : Fin (2 ^ Λ) → Fin T → Table (Fin n), (∀ ι l, Free (D l) (φ ι l)) ∧ f = ∑ ι, ∏ l, φ ι l := by
  obtain ⟨φ, a, b⟩ := h
  refine ⟨φ, a, funext fun x => ((b x).trans ((sum_eq _ _).trans (sum_congr rfl fun ι _ => prod_eq _ _))).trans ?_⟩
  exact (table_apply (X := Fin n) φ x).symm

/-- Proposition 18.25, as the working definitions state it. -/
theorem formsGivePads_by_translation (Pi : PadsIff) (Fo : TwoPartFormsGivePads) : Generic.FormsGivePads := by
  intro κ j z n T τ Λ s ε room H
  refine (Pi _ _ _ _ _ _ (Nat.two_pow_pos j) room.2.2.1).2 ?_
  rw [loss_cast]
  refine Fo κ j z n τ Λ s ε (Fin T) (by rwa [Fintype.card_fin]) fun G D Z dj hD hZ => ?_
  obtain ⟨r, F, prf, form⟩ :=
    H (fun a i => i ∈ G a) _ _ (fun a b i p q => by_contra fun ne => disjoint_left.1 (dj ne) p q)
      (rule_of hD) (rule_of hZ)
  have : Nonempty (Fin T) := ⟨⟨0, room.2.2.2.2.1⟩⟩
  refine ⟨Fin (r + 1), inferInstance, inferInstance, _, Pseudorandom.curry (α := F2) (Pseudorandom.restrict (α := F2)
    ((pseudorandom_iff (ι := V _ × V _ × V n) _ s ε).1 prf) (Equiv.prodAssoc ..).injective), fun k i => ?_⟩
  obtain ⟨f, g, hf, hg, eq⟩ := form k i.1 i.2
  rw [length_all] at hg
  obtain ⟨φ, a, rfl⟩ := form_of hf
  obtain ⟨ψ, b, rfl⟩ := form_of hg
  refine twoForm_mk (Fintype.card_fin _).le (Fintype.card_fin _).le φ (fun c => ψ c 0)
    (fun c => ψ c 1) a (fun c => b c 0) (fun c => b c 1) ?_
  simp only [← Fin.prod_univ_two]
  exact funext eq

/-- Proposition 18.26, as the working definitions state it. -/
theorem rows (Pi : PadsIff) (Ro : TwoPartIdentityGivesPads) : Generic.IdentityGivesPads := by
  intro κ j z n T τ Λ b s ε room hb H
  refine (Pi _ _ _ _ _ _ (Nat.two_pow_pos j) room.2.2.1).2 ?_
  rw [loss_cast]
  refine Ro κ j z n T τ Λ b s ε room hb fun f lo hi => ?_
  obtain ⟨r, θ, prf, H⟩ := H f lo hi
  refine ⟨Fin (r + 1), inferInstance, inferInstance, _, (pseudorandom_iff (ι := V n × V n × V n) _ s ε).1 prf,
    fun k p hp a => ?_⟩
  obtain ⟨e, H⟩ := H k p hp a
  refine ⟨e, fun o => ?_⟩
  obtain ⟨W, h, c, d⟩ := H o
  refine ⟨W, h, c, fun x y => (d x y).trans ?_⟩
  exact congrArg₂ (fun u v : F2 => u + v) (sum_eq _ _) ((sum_eq _ _).trans (sum_congr rfl fun ι _ => prod_eq _ _))

end Pke.GeneralProof
