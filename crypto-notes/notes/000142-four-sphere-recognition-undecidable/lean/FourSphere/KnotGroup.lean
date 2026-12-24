import FourSphere.KnotGroup.TrivialCase
import FourSphere.KnotGroup.NontrivialCase
import FourSphere.KnotGroup.Parameters
import FourSphere.KnotGroup.Dominoes

/-!
# The group theory: one long relation encodes the word problem

The group `Π` is put together from the groups of twist-spun trefoils, with one relation for each block except the switch
(`Relations`, `Presentation`, `Dominoes`). The word problem of `Q` becomes membership in a subgroup `H` (`Involutions`,
`Membership`). Turning the dials takes the long relation apart into relations that make `eₘ` commute with `H`
(`TrivialCase`), and a model shows that it commutes with nothing else (`NontrivialCase`).
-/
namespace FourSphere

open KnotGroup

/-- **Proposition 4.3.** If `w = 1` in `Q`, then the test element `u_w` is trivial in `Π`. Otherwise `u_w` and `μ_V`
freely generate a free group of rank 2. -/
theorem main_proposition {n : ℕ} (Rs : List (FreeGroup (Fin n))) (p : Parameters (conjugators Rs).length)
    (words : p.κ = (conjugators Rs).get) (w : FreeGroup (Fin n)) :
    (TrivialIn Rs w → (blocks p).test (starWord w) = 1) ∧
      (¬TrivialIn Rs w → FreePair ((blocks p).test (starWord w)) (blocks p).μV) := by
  rw [← starWord_mem_iff, ← words]
  refine ⟨(relations p).test_eq_one, fun out => ?_⟩
  obtain ⟨G, _, c, R, free⟩ := exists_free_model p
  obtain ⟨φ, rfl⟩ := exists_hom p R
  exact .of_map φ (((blocks p).mapsEncoding_map φ).test _ ▸ free _ out)

/-- For every finitely presented group, some row of dominoes has test elements for its word problem. -/
theorem exists_test (n : ℕ) (relators : List (Word n)) :
    ∃ (G : Type) (_ : Group G) (μ : G) (u : Word n → G), Dominoes G μ ∧ IsTest relators μ u := by
  obtain ⟨k, Rs, rewrite, embeds⟩ := exists_embedding_involutions relators
  obtain ⟨p, words⟩ := exists_parameters (conjugators Rs).get
  have main := main_proposition Rs p words
  refine ⟨_, _, _, fun w => (blocks p).test (starWord (rewrite (.mk w))), dominoes p, ?_, fun w => ?_,
    fun w h => (main _).1 ((embeds w).2 h), fun w h => (main _).2 (mt (embeds w).1 h)⟩
  · have word : IsComputableWord (FreeGroup.mk : Word n → _) :=
      ⟨n, .of, fun w => w, by computable, fun _ => FreeGroup.evalWord_of.symm⟩
    simp only [Blocks.test, starWord, bracket_eq_commutator]
    exact (IsComputableWord.const _).commutator
      ((((word.map rewrite).map inLetters).inv.commutator (.const _)).map (blocks p).value).inv
  · rw [Blocks.test, bracket_eq_commutator]
    exact Subgroup.commutator_mem_commutator trivial trivial

end FourSphere
