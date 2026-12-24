import Superlinear.Sums.Tseitin

/-! # Cells, wired by one permutation (Step 2 of Proposition 8.4)

After Tseitin's transformation, a variable may still be read by many factors. So give every argument of every factor a
variable of its own, a *slot*, and link the slots of each old variable in a cycle. All the wiring of an array count is
then one permutation of the slots of a site, with a jump to another site for each slot.

A *cell* consists of four slots and a table of three of them. The paper calls the slots positions, and keeps a bit of
the input at the one that the table skips, whereas here the input has slots of its own. Both the universal sum and the
first network of a stage (`Bundles/ToNetwork.lean`) are read off this form. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
variable {G J Q S W : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] [DecidableEq J] [Fintype Q]
  [Fintype S] [DecidableEq S]

/-- The copy constraints: at every site, the slot `p` agrees with the slot `next p` at the offset `jump p`. -/
def Consistent (next : S → S) (jump : S → G) (Z : G → S → F2) : Prop := ∀ a p, Z (a + jump p) (next p) = Z a p

/-- Suppose that the slot `p` is meant to hold the variable `var p` of the site at the offset `offset p`. There are copy
constraints that hold exactly if the slots are filled in this way from some array `Y` of variables. -/
theorem exists_copy_constraints {var : S → W} (onto : Function.Surjective var) (offset : S → G) :
    ∃ (next : Equiv.Perm S) (jump : S → G), ∀ Z,
      Consistent next jump Z ↔ ∃ Y : G → W → F2, (fun a p => Y (offset p + a) (var p)) = Z := by
  classical
  -- The permutation has one cycle for each variable.
  choose cycle isCycle _ using fun w => (univ : Finset {p // var p = w}).exists_cycleOn
  let next : Equiv.Perm S :=
    ((Equiv.sigmaFiberEquiv var).symm.trans (Equiv.sigmaCongrRight cycle)).trans (Equiv.sigmaFiberEquiv var)
  have same (p : S) : var (next p) = var p := (cycle (var p) ⟨p, rfl⟩).2
  refine ⟨next, fun p => offset p - offset (next p), fun Z => ⟨fun consistent => ?_, ?_⟩⟩
  · -- Read each variable off one of its slots. The value is the same all along the cycle.
    choose first isFirst using onto
    refine ⟨fun a w => Z (a - offset (first w)) (first w), funext fun a => funext fun p => ?_⟩
    have step (w : W) (x : {p // var p = w}) (b : G) : Z (b - offset (cycle w x)) (cycle w x) = Z (b - offset x) x := by
      obtain ⟨x, rfl⟩ := x
      rw [← consistent (b - offset x) x, sub_add_sub_cancel]
      rfl
    obtain ⟨n, -, reaches⟩ := (isCycle (var p)).exists_pow_eq (mem_univ ⟨p, rfl⟩) (mem_univ ⟨_, isFirst _⟩)
    have along := Function.Iterate.rec (fun x : {q // var q = var p} => Z (offset p + a - offset x) x = Z a p)
      (a := ⟨p, rfl⟩) (by simp) (fun x h => (step _ x _).trans h) n
    rwa [Equiv.Perm.iterate_eq_pow, reaches] at along
  · rintro ⟨Y, rfl⟩ a p
    exact congrArg₂ Y (by beta_reduce; abel) (same p)

/-- **An array count as cells.** Let every site have slots `S`, among which `slot` names one for each bit `j` of the
array `D` that is read, and four for each cell `q`. If there are `2s + 2` cells, then a count `Φ` of size `s` is the
sum, over the consistent settings of the other slots, of the product of the tables of all cells. As in
`IsArrayCount.local_factors`, we say this by summing `Φ` against an arbitrary function `f`. -/
theorem IsArrayCount.cells {Φ : (G → J → F2) → ℝ} {s : ℕ} (h : IsArrayCount (arrays _ _) Φ s)
    (slot : J ⊕ Q × Option (Fin 3) ↪ S) (enough : 2 * s + 2 ≤ Fintype.card Q) :
    ∃ (table : Q → Word 3 → F2 × F2) (next : Equiv.Perm S) (jump : S → G), ∀ f : (G → J → F2) → ℝ,
      ∑ D, Φ D * f D = ∑ Z : G → S → F2, 𝟙[Consistent next jump Z] *
        ((∏ a, ∏ q, signedValue (table q fun i => Z a (slot (.inr (q, some i))))) *
          f fun a j => Z a (slot (.inl j))) := by
  obtain ⟨W, _, _, _, factor, few, isLocal, value⟩ := h.local_factors Q (by omega)
  have : Nonempty (J ⊕ W) := ⟨.inr (Classical.arbitrary W)⟩
  choose arg table isTable using fun q => (isLocal q).exists_table
  -- Three slots of a cell hold the arguments of its factor. The fourth makes sure that every variable has a slot.
  obtain ⟨spare⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Q) (by omega)
  let meaning : J ⊕ Q × Option (Fin 3) → G × (J ⊕ W)
    | .inl j => (0, .inl j)
    | .inr (q, some i) => arg q i
    | .inr (q, none) => (0, .inr (Function.invFun spare q))
  obtain ⟨content, content_slot⟩ : ∃ content : S → G × (J ⊕ W), ∀ x, content (slot x) = meaning x :=
    ⟨_, slot.injective.extend_apply meaning fun _ => Classical.arbitrary _⟩
  have onto : Function.Surjective fun p => (content p).2
    | .inl j => ⟨slot (.inl j), by simp [content_slot, meaning]⟩
    | .inr w => ⟨slot (.inr (spare w, none)), by
      simp [content_slot, meaning, Function.leftInverse_invFun spare.injective w]⟩
  obtain ⟨next, jump, consistent⟩ := exists_copy_constraints onto fun p => (content p).1
  -- Filling the slots is a bijection from the arrays of variables to the consistent settings.
  let fill (Y : G → J ⊕ W → F2) (a : G) (p : S) : F2 := Y ((content p).1 + a) (content p).2
  have injective : Function.Injective fill := fun Y Y' same => by
    funext a w
    obtain ⟨p, rfl⟩ := onto w
    simpa [fill] using congrFun (congrFun same (-(content p).1 + a)) p
  refine ⟨table, next, jump, fun f => (value f).trans ?_⟩
  refine Fintype.sum_of_injective fill injective _ _
    (fun Z other => mul_eq_zero_of_left (ind_neg (mt (consistent Z).1 other)) _) fun Y => ?_
  rw [ind_pos ((consistent (fill Y)).2 ⟨Y, rfl⟩), one_mul]
  simp only [fill, content_slot, meaning, zero_add, isTable]

end Superlinear
