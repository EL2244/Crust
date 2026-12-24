import KeysThatCompose.Formulas.LiteralRules

/-!
# A formula is a line

All lines of a derivation have the same shares: one for each position that occurs anywhere, and a spare one.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

abbrev Share (places : Finset Position) : Type := Option {π // π ∈ places}

variable {G : Type} [Group G] (places : Finset Position) (known : Finset (Literal G))

/-- The scheme in which a formula shares a bit. -/
def Formula.scheme (A : Formula G) : Scheme (Share places) where
  carrier := {p | p.2 (among places []) = p.1 ∧ A.Shares fun π => p.2 (among places π)}
  zero_mem' := ⟨rfl, fun π => by cases A.part π <;> simp [Splits]⟩
  add_mem' hp hq := ⟨congrArg₂ (· + ·) hp.1 hq.1, fun π => by
    have first := hp.2 π
    have second := hq.2 π
    generalize A.part π = B at first second
    cases B <;> simp only [Splits, Prod.snd_add, Pi.add_apply] at * <;> grind⟩
  smul_mem' b p hp := ⟨congrArg (b * ·) hp.1, fun π => by
    have splits := hp.2 π
    generalize A.part π = B at splits
    cases B <;> simp only [Splits, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at * <;> grind⟩

/-- All positions of the formula are among the `places`, and all its literals are `known`. -/
structure Covers (A : Formula G) : Prop where
  positions : ∀ o ∈ A.leaves, ∀ π, π <+: o → π ∈ places
  literals : ∀ C ∈ A.literals, C ∈ known

/-- All positions in the given formulas. -/
def placesIn (formulas : List (Formula G)) : Finset Position :=
  (formulas.flatMap fun A => A.leaves.flatMap fun o => (List.range (o.length + 1)).map fun k => o.take k).toFinset

/-- All literals in the given formulas. -/
def literalsIn [DecidableEq G] (formulas : List (Formula G)) : Finset (Literal G) :=
  (formulas.flatMap fun A => A.literals).toFinset

theorem covers_of_mem [DecidableEq G] {formulas : List (Formula G)} {A : Formula G} (h : A ∈ formulas) :
    Covers (placesIn formulas) (literalsIn formulas) A := by
  constructor <;> simp only [placesIn, literalsIn, List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_range]
  · exact fun o leaf π above =>
      ⟨A, h, o, leaf, π.length, Nat.lt_succ_of_le above.length_le, (List.prefix_iff_eq_take.1 above).symm⟩
  · exact fun C mem => ⟨A, h, mem⟩

variable {places known} {A : Formula G}

def Formula.labelOf (A : Formula G) (v : Share places) : Literal G := v.elim blank fun π => (A.part π.1).label

theorem Covers.root (h : Covers places known A) : [] ∈ places :=
  let ⟨o, leaf⟩ := A.exists_leaf
  h.positions o leaf [] o.nil_prefix

theorem Covers.inner (h : Covers places known A) {π : Position} (compound : ¬(A.part π).IsLiteral) (b : Bool) :
    π ∈ places ∧ π ++ [b] ∈ places :=
  let ⟨o, leaf, below⟩ := exists_leaf_below compound b
  ⟨h.positions o leaf π ((π.prefix_append _).trans below), h.positions o leaf _ below⟩

theorem Covers.labelOf (h : Covers places known A) (π : Position) : A.labelOf (among places π) = (A.part π).label := by
  unfold among
  split_ifs with mem
  exacts [rfl, (label_eq_blank fun leaf => mem (h.positions π leaf π (List.prefix_refl π))).symm]

theorem Covers.mem_scheme (h : Covers places known A) {c : Position → F2} (shares : A.Shares c) :
    (c [], fun v : Share places => v.elim 0 fun π => c π.1) ∈ A.scheme places := by
  refine ⟨by simp only [among_of_mem h.root, Option.elim_some], fun π => ?_⟩
  by_cases literal : (A.part π).IsLiteral
  · exact splits_of_isLiteral literal ..
  · simpa only [among_of_mem (h.inner literal false).1, among_of_mem (h.inner literal _).2, Option.elim_some]
      using shares π

variable (places) in
def Formula.line [Finite G] {S : Type} (H : ℕ → Subgroup G) (A : Formula G) : Line (Share places) (Keys S G) :=
  ⟨fun v => meaning H (A.labelOf v), A.scheme places⟩

end KeysThatCompose.Logic
