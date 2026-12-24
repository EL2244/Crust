import KeysThatCompose.Formulas.Gadgets

/-!
# A move and a gadget for each rule about literals (Lemma 7.2)

A derivation lists its lines and does not say which rules it uses. The parties cannot test the side conditions of a
rule, but they need not: premise and conclusion alone determine a move and a gadget, and these work whenever some rule
leads from the one to the other.
-/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Derivations Formula

variable {α G X S : Type} [DecidableEq α]

/-- `a` as a member of `s`, if it is one. -/
def among (s : Finset α) (a : α) : Option {a // a ∈ s} := if h : a ∈ s then some ⟨a, h⟩ else none

theorem among_of_mem {s : Finset α} {a : α} (h : a ∈ s) : among s a = some ⟨a, h⟩ := dite_eq_left h

/-! ## The choice -/

variable [Group G] [DecidableEq G] (known : Finset (Literal G))

/-- When a literal is refined, each case gets a slot. Slots are named by the literals that are `known` to occur. -/
def slotsOf (conclusions : List (Literal G)) : Finset (Option known) :=
  (conclusions.map fun C => among known C).toFinset

/-- The coset representative that leads from `P` to the case in a given slot. -/
def representative (P : Literal G) (τ : Option known) : G := τ.elim 1 fun C => C.1.2.2 * P.2.2⁻¹

variable [Finite G] [MulAction G X] (H : ℕ → Subgroup G) (x : X)

/-- From one literal to another: swap if that fits, and otherwise shift. -/
def Move.toward (P R : Literal G) : Move S G X :=
  if R = (P.1, P.2.2, P.2.1) then shift H R 1 1 else shift H R (R.2.1 * P.2.1⁻¹) 0

/-- From one literal to several: Bob spreads his points over the cases, … -/
def Move.spread (P : Literal G) (conclusions : List (Literal G)) : Move known G X where
  run p j τ := if τ ∈ slotsOf known conclusions then thrice (representative known P τ) • p j none else thrice x
  result := (onBlocks H P).lift.spread ((uniformIn (H (conclusions.headD blank).1)).map fun h => thrice h)
    (slotsOf known conclusions) fun τ => thrice (representative known P τ)

/-- … and one round splits them. -/
def Gadget.split (conclusions : List (Literal G)) : Gadget known G X :=
  direct H x (.split (thrice x) ((uniformIn (H (conclusions.headD blank).1)).map fun h => thrice h)
    (slotsOf known conclusions)) fun C => among known C

/-- The last round of a conjugation or a commutator, after a round that has made a literal about pairs. -/
def Gadget.throughPairs (I : Inference (Triple G) (Triple X) (Option S)) (i j : ℕ) (c d : G) : Gadget S G X :=
  (direct H x (Inference.unpair (uniformIn (H j)) c).everywhere).after I
    (.paired (uniformIn (H i)) (uniformIn (H j)) c d)

/-- From two literals to one: chain if that fits, or else conjugate if that fits, and otherwise take a commutator. -/
def Gadget.combine (P Q R : Literal G) : Gadget S G X :=
  if Q = (P.1, P.2.2, R.2.2) ∧ R = (P.1, P.2.1, Q.2.2) then
    direct H x (Inference.single 0 (uniformIn (H R.1)) (fun p _ => p 1) (fun _ q => q 0) fun _ => 1).lift.everywhere
  else if R = (Q.1, 1, P.2.2⁻¹ * Q.2.2 * P.2.2) then
    throughPairs H x (.pairUp x (uniformIn (H P.1)) (uniformIn (H Q.1)) Q.2.2) P.1 Q.1 P.2.2 (Q.2.2 * P.2.2)
  else
    (throughPairs H x (.untriple x (uniformIn (H Q.1)) (uniformIn (H R.1))) Q.1 R.1 Q.2.2
      (P.2.2 * Q.2.2 * P.2.2⁻¹)).after
      (.tripleUp x (uniformIn (H P.1)) (uniformIn (H Q.1)) (uniformIn (H R.1)) P.2.2 Q.2.2)
      (.tripled (uniformIn (H P.1)) (uniformIn (H Q.1)) (uniformIn (H R.1)) P.2.2 Q.2.2)

open Classical in
/-- The move for a rule that leads from the literal `P` to `B`. -/
def chooseMove (P : Literal G) (B : Formula G) : Move known G X :=
  if B.IsLiteral then .toward H P B.label else .spread known H x P B.literals

open Classical in
/-- The gadget for a rule that leads from `A`, which has one or two literals, to `B`. -/
def chooseGadget (A B : Formula G) : Gadget known G X :=
  if A.IsLiteral then if B.IsLiteral then .keep H x B.label else .split known H x B.literals
  else if A.either = 1 then .direct H x (Inference.contract (uniformIn (H B.label.1))).lift.everywhere
  else .combine H x (A.child false).label (A.child true).label B.label

theorem either_chooseGadget (A B : Formula G) : (chooseGadget known H x A B).first.either = A.either := by
  rw [chooseGadget, Gadget.combine]
  split_ifs <;> cases A <;> first | rfl | simp_all

/-- The chosen move and gadget lead from the one formula to the other within `r` rounds. -/
inductive ChoiceWorks (r : ℕ) : Formula G → Formula G → Prop
  | unary {P B} : B.IsClause → (chooseMove known H x P B).Valid H x P →
      (chooseGadget known H x (lit P) B).Valid H x r (chooseMove known H x P B).result
        (chooseMove known H x P B).result B.literals → ChoiceWorks r (lit P) B
  | binary {P Q R} : (Gadget.combine (S := known) H x P Q R).Valid H x r (meaning H P) (meaning H Q) [R] →
      ChoiceWorks r (lit P ⋏ lit Q) (lit R)

variable {known H x} {i j k r : ℕ} {z z₀ z₁ z₂ z₀' z₁' c d t w : G}

/-! ## Swap and shift -/

theorem ChoiceWorks.of_toward {P R : Literal G} (h : (Move.toward (S := known) H P R).Valid H x P) :
    ChoiceWorks known H x r (lit P) (lit R) := by
  have result : (Move.toward (S := known) (X := X) H P R).result = meaning H R := by
    rw [Move.toward]
    split_ifs <;> rfl
  exact .unary trivial (by simpa [chooseMove]) (by simpa [chooseMove, chooseGadget, result] using Gadget.valid_keep)

theorem ChoiceWorks.swap : ChoiceWorks known H x r (lit (i, z₀, z₁)) (lit (i, z₁, z₀)) := by
  refine .of_toward ?_
  rw [Move.toward, ite_eq_left rfl]
  exact Move.valid_shift (Derivations.Literal.shiftsTo_of (by simp) (by simp) (by simp)).swap

theorem ChoiceWorks.shift (g : G) (le : ∀ h ∈ H i, g * h * g⁻¹ ∈ H j) (h₀ : z₀' * (g * z₀)⁻¹ ∈ H j)
    (h₁ : z₁' * (g * z₁)⁻¹ ∈ H j) : ChoiceWorks known H x r (lit (i, z₀, z₁)) (lit (j, z₀', z₁')) := by
  by_cases swapped : (j, z₀', z₁') = (i, z₁, z₀)
  · exact swapped ▸ .swap
  -- The key `z₀' * z₀⁻¹` lies in the same coset as `g`, and so does just as well.
  refine .of_toward ?_
  rw [Move.toward, ite_eq_right swapped]
  refine Move.valid_shift (Derivations.Literal.shiftsTo_of (fun h hh => ?_) (by simp) ?_)
  · simpa [mul_assoc] using mul_mem (mul_mem h₀ (le h hh)) (inv_mem h₀)
  · simpa [mul_assoc] using mul_mem h₁ (inv_mem h₀)

/-! ## Refine -/

omit [DecidableEq G] [Finite G] in
theorem eq_of_same_coset {K : Subgroup G} {T : List G} (distinct : T.Pairwise fun t t' => t * t'⁻¹ ∉ K) :
    ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ K → t = t' :=
  have : Std.Symm fun t t' : G => t * t'⁻¹ ∉ K := ⟨fun _ _ => mt fun same => by simpa using inv_mem same⟩
  fun _ ht _ ht' => not_imp_not.1 (distinct.forall ht ht')

theorem valid_spread_and_split {T : List G} {l : List (Literal G)} (cover : ∀ h, h ∈ H i ↔ ∃ t ∈ T, h * t⁻¹ ∈ H j)
    (distinct : T.Pairwise fun t t' => t * t'⁻¹ ∉ H j) (eq : l = T.map fun t => (j, 1, t * z))
    (isKnown : ∀ C ∈ l, C ∈ known) : let m := Move.spread known H x (i, 1, z) l
    m.Valid H x (i, 1, z) ∧ (Gadget.split known H x l).Valid H x 1 m.result m.result l := by
  have group : (l.headD blank).1 = j := by
    cases T with
    | nil => simpa using cover 1
    | cons => exact eq ▸ rfl
  let slot (t : G) := among known (j, 1, t * z)
  have slots : slotsOf known l = (T.map slot).toFinset := by rw [slotsOf, eq, List.map_map]; rfl
  have back {t} (ht : t ∈ T) : representative known (i, 1, z) (slot t) = t := by
    simp [representative, slot, among_of_mem (isKnown (j, 1, t * z) (eq ▸ List.mem_map_of_mem ht))]
  have cosets := Cosets.lift <| cosets_of_partition (H := H i) (H' := H j) (cases := (T.map slot).toFinset)
    (t := representative known (i, 1, z))
    (fun h => by simpa only [cover, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and] using
      exists_congr fun t => and_congr_right fun ht => by rw [back ht])
    (by simpa only [List.mem_toFinset, List.forall_mem_map] using fun t ht t' ht' same =>
      congrArg slot (eq_of_same_coset distinct t ht t' ht' (by rwa [back ht, back ht'] at same)))
  simp only [Move.spread, Gadget.split, group, slots]
  subst eq
  refine ⟨⟨isMask_spreadMask cosets.mask, fun held =>
    cosets.heldBy_spread (P := (onBlocks H (i, 1, z)).lift) (.of_everywhere held)⟩, Gadget.valid_direct_of_slots
    (cosets.valid_split (P := (onBlocks H (i, 1, z)).lift)
      (R := fun τ => (onBlocks H (j, 1, representative known (i, 1, z) τ * z)).lift) rfl fun _ => ⟨rfl, rfl, rfl⟩)
    (List.forall_mem_map.2 fun t ht => ?_) fun bits => ?_⟩
  · exact ⟨List.mem_toFinset.2 (List.mem_map_of_mem ht), congrArg (fun t => meaning H (j, 1, t * z)) (back ht).symm⟩
  · refine (List.sum_toFinset bits (List.pairwise_map.2 (distinct.imp_of_mem fun ht ht' apart same => ?_))).trans
      (by rw [List.map_map, List.map_map]; rfl)
    exact apart (by simp [(back ht).symm.trans ((congrArg _ same).trans (back ht'))])

theorem ChoiceWorks.refine {T : List G} {B : Formula G} (cover : ∀ h, h ∈ H i ↔ ∃ t ∈ T, h * t⁻¹ ∈ H j)
    (distinct : T.Pairwise fun t t' => t * t'⁻¹ ∉ H j) (disjuncts : B.disjuncts = T.map fun t => lit (j, 1, t * z))
    (isKnown : ∀ C ∈ B.literals, C ∈ known) (pos : 0 < r) : ChoiceWorks known H x r (lit (i, 1, z)) B := by
  obtain ⟨clause, eq⟩ := isClause_of_disjuncts (l := T.map fun t => (j, 1, t * z)) (by rwa [List.map_map])
  cases B with
  | lit R =>
    -- With only one case, this is a shift.
    obtain ⟨t, rfl, ⟨⟩⟩ := List.map_eq_singleton_iff.1 disjuncts.symm
    have mem : t ∈ H j := by simpa using (cover 1).1 (one_mem _)
    exact .shift 1 (fun h hh => by simpa using mul_mem (show h * t⁻¹ ∈ H j by simpa using (cover h).1 hh) mem)
      (by simp) (by simpa)
  | and => exact clause.elim
  | or =>
    obtain ⟨move, gadget⟩ := valid_spread_and_split (x := x) cover distinct eq isKnown
    refine .unary clause ?_ ?_ <;> simp only [chooseMove, chooseGadget, isLiteral_lit, not_isLiteral_or, ↓reduceIte]
    exacts [move, gadget.mono pos]

/-! ## Chain, conjugate and commutator -/

namespace Gadget
open Subgroup (normalizer)
open scoped commutatorElement

theorem valid_chain : (combine (S := S) H x (i, z₀, z₁) (i, z₁, z₂) (i, z₀, z₂)).Valid H x 1 (meaning H (i, z₀, z₁))
    (meaning H (i, z₁, z₂)) [(i, z₀, z₂)] := by
  rw [combine, ite_eq_left ⟨rfl, rfl⟩]
  exact valid_direct (Inference.valid_through (P := .of (H i) z₀ z₁) (Q := .of (H i) z₁ z₂) (R := .of (H i) z₀ z₂)
    (isMask_uniformIn _) (z₁ • x) (fun _ _ hp hq => ⟨hp 1, hq 0⟩) fun _ _ hp hq => ⟨hp 1, hq 0⟩).lift.everywhere

/-- Chaining has no side condition, so it does no harm if it fits where another rule was meant. -/
theorem valid_unless_chain {P Q R : Literal G} (pos : 0 < r)
    (h : ¬(Q = (P.1, P.2.2, R.2.2) ∧ R = (P.1, P.2.1, Q.2.2)) →
      (combine (S := S) H x P Q R).Valid H x r (meaning H P) (meaning H Q) [R]) :
    (combine (S := S) H x P Q R).Valid H x r (meaning H P) (meaning H Q) [R] := by
  refine (em _).elim (fun fits => ?_) h
  obtain ⟨⟨i, z₀, z₁⟩, ⟨_, _, z₂⟩, ⟨_, _, _⟩⟩ := P, Q, R
  obtain ⟨⟨⟩, ⟨⟩⟩ := fits
  exact valid_chain.mono pos

omit [DecidableEq G] in
theorem valid_throughPairs {I : Inference (Triple G) (Triple X) (Option S)} {P Q : Derivations.Literal (Triple G)}
    (h : I.Valid (thrice x) P Q fun _ => .paired (uniformIn (H i)) (uniformIn (H j)) c d)
    (normal : H i ≤ normalizer (H j)) (hc : c ∈ normalizer (H j)) (slots : I.slots = {none} := by rfl) :
    (throughPairs H x I i j c d).Valid H x 2 P.everywhere Q.everywhere [(j, 1, c⁻¹ * d)] :=
  (valid_direct (C := (j, 1, c⁻¹ * d)) (Inference.valid_unpair normal hc d).everywhere).after h
    (isMask_pairedMask normal) one_pos slots

theorem valid_conjugate (normal : H i ≤ normalizer (H j)) (hc : c ∈ normalizer (H j))
    (commute : ∀ g ∈ H i, ⁅g, w⁆ ∈ H j) : (combine (S := S) H x (i, 1, c) (j, 1, w) (j, 1, c⁻¹ * w * c)).Valid H x 2
      (meaning H (i, 1, c)) (meaning H (j, 1, w)) [(j, 1, c⁻¹ * w * c)] := by
  refine valid_unless_chain two_pos fun misfit => ?_
  rw [combine, ite_eq_right misfit, ite_eq_left rfl, mul_assoc]
  exact valid_throughPairs (Inference.valid_pairUp normal commute c) normal hc

theorem valid_commutator (h : CommuteModulo (H i) (H j) (H k)) (ht : t ∈ normalizer (H k)) (hc : c ∈ normalizer (H k))
    (central : ∀ g ∈ H i ⊔ H j, ⁅g, t⁆ ∈ H k ∧ ⁅g, c⁆ ∈ H k) :
    (combine (S := S) H x (i, 1, t) (j, 1, c) (k, 1, c⁻¹ * t * c * t⁻¹)).Valid H x 3 (meaning H (i, 1, t))
      (meaning H (j, 1, c)) [(k, 1, c⁻¹ * t * c * t⁻¹)] := by
  have left {u} (hu : u ∈ H i) := central u (le_sup_left (a := H i) hu)
  by_cases conjugate : ((k, 1, c⁻¹ * t * c * t⁻¹) : Literal G) = (j, 1, t⁻¹ * c * t)
  -- If conjugation fits as well, then its side conditions are among those of the commutator.
  · obtain rfl : k = j := congrArg Prod.fst conjugate
    exact conjugate ▸ (valid_conjugate h.left ht fun _ hu => (left hu).2).mono (by decide)
  refine valid_unless_chain (by decide) fun misfit => ?_
  rw [combine, ite_eq_right misfit, ite_eq_right conjugate, mul_assoc c⁻¹, mul_assoc c⁻¹]
  exact (valid_throughPairs (Inference.valid_untriple h t c) h.right hc).after
    (Inference.valid_tripleUp h (fun v hv => (central v (le_sup_right (b := H j) hv)).1)
      fun _ hu => commutator_conj_mem ht hc (left hu).1 (left hu).2) (isMask_tripledMask h)

end Gadget
end KeysThatCompose.Logic
