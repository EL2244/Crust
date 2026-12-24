import AnyHardCode.Advice.Derivation.Giant.Exchange

/-! # The exceptions disappear

Some symmetry takes any set near a base, and its exceptions to free points of the base. So by `nearBase`, each point fewer cuts
the number of exceptions by a factor `c / (c + 1)`. This is Lemma 11.6. But the number is at most linear in the size of the set,
so it must be zero for sets that are only a little larger than the premises. Hence `t`-fold transitivity gives `(t + 1)`-fold
transitivity. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups

/-- Two nested sets can be taken to any two others of the same sizes. -/
theorem exists_perm_of_nested {Ω : Type} [Finite Ω] [DecidableEq Ω] {A B A' B' : Finset Ω} (nested : A ⊆ B) (nested' : A' ⊆ B')
    (inner : #A = #A') (outer : #B = #B') : ∃ g : Perm Ω, (∀ p ∈ A, g p ∈ A') ∧ ∀ p ∈ B \ A, g p ∈ B' \ A' := by
  have apart {A B : Finset Ω} : (Sum.elim Subtype.val Subtype.val : A ⊕ ↥(B \ A) → Ω).Injective :=
    Subtype.val_injective.sumElim Subtype.val_injective (by grind)
  have rest : #(B \ A) = #(B' \ A') := by rw [card_sdiff_of_subset nested, card_sdiff_of_subset nested', inner, outer]
  obtain ⟨g, maps⟩ := Perm.exists_extending_pair _ _ apart
    (apart.comp ((equivOfCardEq inner).sumCongr (equivOfCardEq rest)).injective)
  exact ⟨g, fun p mem => (maps (.inl ⟨p, mem⟩) : g p = _) ▸ Subtype.prop _,
    fun p mem => (maps (.inr ⟨p, mem⟩) : g p = _) ▸ Subtype.prop _⟩

namespace Giant
variable (G : Giant) {U Z V X : Finset G.Ω} {n ξ ξ' : ℕ}

/-! ## Taking a set near the base -/

/-- The permutation `φ` takes `V` near the base, and the exceptions `X` to free points of the base. -/
@[efficient] abbrev Approaches (U Z : Finset G.Ω) (n : ℕ) (V X : Finset G.Ω) (φ : Perm G.Ω) : Prop :=
  G.Near U Z n (V.image fun p => φ p) ∧ ∀ p ∈ V ∩ X, φ p ∈ U \ Z

variable {G} in
/-- It is enough to prescribe `t` points. Send them into the base, around a set `J` of spare free points. -/
theorem exists_approach (base : G.IsBase U Z) (size : G.degree ≤ #V ∧ #V ≤ n ∧ n ≤ G.degree + G.depth)
    (modest : #X ≤ G.loss * G.depth) :
    ∃ B ⊆ V, #B = G.degree ∧ ∃ g : Perm G.Ω, ∀ φ : Perm G.Ω, (∀ p ∈ B, φ p = g p) → G.Approaches U Z n V X φ := by
  have := G.sizes
  obtain ⟨cardU, cardZ⟩ := base
  have free := le_card_sdiff Z U
  have exceptions : #(V ∩ X) ≤ #X := card_le_card inter_subset_right
  obtain ⟨J, spare, cardJ⟩ := exists_subset_card_eq (s := U \ Z) (n := G.spare) (by omega)
  obtain ⟨X', targets, cardX⟩ := exists_subset_card_eq (s := (U \ Z) \ J) (n := #(V ∩ X)) (by grw [← le_card_sdiff]; omega)
  obtain ⟨B, contains, subset, cardB⟩ := exists_subsuperset_card_eq (inter_subset_left (s₂ := X)) (by omega) size.1
  obtain ⟨g, _, _⟩ := exists_perm_of_nested (B' := U \ J) contains (by grind) cardX.symm
    (by rw [card_sdiff_of_subset (spare.trans sdiff_subset)]; omega)
  refine ⟨B, subset, cardB, g, fun φ agrees => ⟨?_, by grind⟩⟩
  -- Only the other points of `V` can land outside the base or in `J`.
  have others : #((V \ B).image φ) ≤ G.depth := by grw [card_image_le, card_sdiff_of_subset subset]; omega
  have outside : #((V.image fun p => φ p) \ U) ≤ G.depth := (card_le_card (by grind)).trans others
  have unused : #J - #((V \ B).image φ) ≤ #((U \ Z) \ V.image fun p => φ p) :=
    (le_card_sdiff ..).trans (card_le_card (by grind))
  have := Nat.mul_le_mul_left G.loss outside
  rw [Near, card_image_of_injective _ φ.injective]
  omega

/-- Some symmetry takes `V` near the base. -/
@[efficient] def approach (base : G.IsBase U Z) (size : G.degree ≤ #V ∧ #V ≤ n ∧ n ≤ G.degree + G.depth)
    (modest : #X ≤ G.loss * G.depth) : G.transitive ⊢ ⋁ φ : {φ : G.perms // G.Approaches U Z n V X φ.1}, G.moves φ.1.1 V :=
  have := G.sizes
  let suits (B : Finset G.Ω) (g : G.perms) := ∀ φ : G.extensions g.1 B, G.Approaches U Z n V X φ.1
  let B := search (fun B : G.upTo G.degree => B.1 ⊆ V ∧ ∃ g, suits B.1 g) <| by
    obtain ⟨B, subset, card, g, approaches⟩ := exists_approach base size modest
    obtain ⟨g', listed, same⟩ := G.exists_mem_perms g (W := B) (by omega)
    exact ⟨⟨B, G.mem_upTo.2 (by omega)⟩, subset, ⟨g', listed⟩,
      fun φ => approaches _ fun p mem => (agrees φ p mem).trans (same p (.inl mem))⟩
  let g := search (suits B.1.1) B.2.2
  derive premises =>
    have first := G.premise g.1.1 B.1.1 (G.mem_upTo.1 B.1.2).1 ⟮premises⟯
    (G.extend V B.2.1 (by omega) ⟮first⟯).cases fun φ there => .intro ⟨⟨φ.1, (mem_filter.1 φ.2).1⟩, g.2 φ⟩ there

/-! ## Lemma 11.6 -/

/-- Any set of the right size will do as a base. -/
@[efficient] def someBase (large : G.room ≤ Fintype.card G.Ω) : {U : G.upTo G.room // #U.1 = G.degree + G.spare} :=
  search _ <| by
    have := G.sizes
    obtain ⟨U, -, card⟩ := (univ : Finset G.Ω).exists_subset_card_eq (n := G.degree + G.spare) (large.trans' (by omega))
    exact ⟨⟨U, G.mem_upTo.2 (by omega)⟩, card⟩

/-- A set with one point fewer has fewer exceptions. Start from any exceptions `X`, take them to free points of a base, and pull
back what is known there. -/
@[efficient] def shrink (V : Finset G.Ω) (large : G.room ≤ Fintype.card G.Ω) (size : #V ≤ n ∧ n ≤ G.degree + G.depth)
    (modest : ξ ≤ G.loss * G.depth) (fraction : ∀ k, (G.loss + 1) * k ≤ G.loss * ξ → k ≤ ξ') :
    G.transitive ⋏ G.allMostlyFree (n + 1) ξ ⊢ G.mostlyFree V ξ' :=
  have := G.sizes
  let U := G.someBase large
  if small : #V ≤ G.degree then derive premises & _ => .intro ⟨∅, by simp⟩ (.all fun σ => G.premise σ.1 V small ⟮premises⟯)
  else derive premises & all =>
    (G.linearlyMany U.1.1 G.spare (G.mem_upTo.1 U.1.2).1 U.2.le ⟮premises⟯).cases fun Z inBase =>
    have base : G.IsBase U.1.1 Z.1 := ⟨U.2, (G.mem_upTo.1 Z.2).1⟩
    (G.linearlyMany V G.depth (by omega) (by omega) ⟮premises⟯).cases fun X free =>
    have old := G.mem_upTo.1 X.2
    (G.approach base ⟨by omega, size⟩ old.1 ⟮premises⟯).cases fun φ there =>
    have fewer : G.fewerIn X.1 V ξ :=
      G.pullFewer (φ.2.1.few base) (fun p mem => ⟨mem_image_of_mem _ mem, fun mem' => φ.2.2 p (mem_inter_of_mem mem mem')⟩)
        ⟮there, G.nearBase _ base φ.2.1 modest ⟮inBase, all⟯⟯
    fewer.cases fun X' free' =>
      have new := G.mem_upTo.1 X'.1.2
      .intro ⟨X'.1.1 ∩ X.1, G.mem_upTo.2 ⟨fraction _ X'.2, (card_le_card inter_subset_left).trans new.2⟩⟩ <|
        G.union (by omega) (by omega) ⟮free', free⟯

/-- The paper's `ξ`: the number of exceptions after `j` such steps. -/
def exceptions : ℕ → ℕ
  | 0 => G.loss * G.depth
  | j + 1 => G.loss * exceptions j / (G.loss + 1)

theorem exceptions_mul_le (j : ℕ) : G.exceptions j * (G.loss + 1) ^ j ≤ G.loss * G.depth * G.loss ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => grw [exceptions, pow_succ', ← mul_assoc, Nat.div_mul_le_self, mul_assoc, ih]; exact le_of_eq (by ring)

theorem exceptions_le (j : ℕ) : G.exceptions j ≤ G.loss * G.depth :=
  Nat.le_of_mul_le_mul_right ((G.exceptions_mul_le j).trans (by gcongr; omega)) (by positivity)

@[ptime] theorem ptime_exceptions {α : Type} {e : α → Tree} {G : α → Giant} {j : α → ℕ} (hG : Efficient e G) (hj : PTime e j) :
    PTime e fun a => (G a).exceptions (j a) :=
  .natRecurrence (σ := fun a => (G a).exceptions) (f := fun a _ ξ => (G a).loss * ξ / ((G a).loss + 1)) (fun _ _ _ => rfl) hj
    (by unfold exceptions; by_parts) (by by_parts) (PTime.pbound (by by_parts)) fun a j _ => (G a).exceptions_le j

/-- Every `c` steps halve the number, so in the end nothing is left. -/
theorem exceptions_eq_zero : G.exceptions (G.depth - 3) = 0 := by
  have halves : 2 * G.loss ^ G.loss ≤ (G.loss + 1) ^ G.loss := by
    simpa [mul_pow_sub_one G.sizes.1.ne', two_mul] using pow_add_mul_le_add_pow G.loss.zero_le (b := 1) (by omega) G.loss
  have start : G.loss * G.depth < 2 ^ (G.scale.ω * 6) := by
    have grows (k : ℕ) := Nat.mul_le_mul_left (G.scale.ω ^ k) G.scale.large
    grw [pow_mul, ← G.scale.ω.lt_two_pow_self, depth, loss]
    linarith [grows 1, grows 2, grows 3, grows 4, grows 5, G.scale.ω_pos]
  refine Nat.lt_one_iff.1 (lt_of_mul_lt_mul_right' ((G.exceptions_mul_le _).trans_lt ?_))
  have steps : G.depth - 3 = G.loss * (G.scale.ω * 6) := Nat.add_sub_cancel ..
  grw [steps, one_mul, pow_mul _ G.loss, pow_mul _ G.loss, ← halves, mul_pow]
  exact Nat.mul_lt_mul_of_pos_right start (Nat.pow_pos (Nat.pow_pos G.sizes.1))

/-- **Lemma 11.6.** Sets of `t + 3` points have no exceptions. -/
@[efficient] def noExceptions (large : G.room ≤ Fintype.card G.Ω) : G.transitive ⊢ G.allMostlyFree (G.degree + 3) 0 :=
  have := G.sizes
  let after (j : ℕ) := G.transitive ⋏ G.allMostlyFree (G.degree + G.depth - j) (G.exceptions j)
  let start : G.transitive ⊢ after 0 := derive premises =>
    premises & .all fun V => G.linearlyMany V.1 G.depth (G.mem_upTo.1 V.2).2 (G.mem_upTo.1 V.2).1 ⟮premises⟯
  let next (j : Fin (G.depth - 3)) : after j ⊢ after (j + 1) := derive premises & all => premises & .all fun V =>
    G.shrink V.1 large ⟨(G.mem_upTo.1 V.2).1, Nat.sub_le ..⟩ (G.exceptions_le j)
      (fun k le => (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])) ⟮premises, all.cast (by congr 1; omega)⟯
  start ≫ .iterate after (G.depth - 3) next ≫ derive _ & all => all.cast (by rw [exceptions_eq_zero]; congr 1; omega)

/-! ## One more point -/

/-- **From `t`-fold to `(t + 1)`-fold transitivity.** A premise places the points of `W`, and then a 3-cycle places `p`. -/
@[efficient] def oneMore (g : Perm G.Ω) (W : Finset G.Ω) (p : G.Ω) (large : G.room ≤ Fintype.card G.Ω) (few : #W ≤ G.degree) :
    G.transitive ⊢ G.moves g (insert p W) :=
  have := G.sizes
  derive premises =>
    have first := G.premise g W few ⟮premises⟯
    (G.extend (insert p W) (subset_insert ..) (by grw [card_insert_le]; omega) ⟮first⟯).cases fun φ almost =>
      let V := insert (g p) (insert (φ.1 p) (W.image fun q => g q))
      have size : #V ≤ G.degree + 2 := by grw [card_insert_le, card_insert_le, card_image_le, few]
      let r := search (fun r => r ∈ univ ∧ r ∉ V) (exists_mem_notMem_of_card_lt_card (large.trans_lt' (by omega)))
      have listed : insert r.1 V ∈ G.upTo (G.degree + 3) := by grw [mem_upTo, card_insert_le]; omega
      ((G.noExceptions large ⟮premises⟯).at ⟨insert r.1 V, listed⟩).cases fun X free =>
        have even : swap (g p) r.1 * swap r.1 (φ.1 p) ∈ altOn (insert r.1 V \ X.1) := by
          have none : X.1 = ∅ := by simpa using (G.mem_upTo.1 X.2).1
          have distinct : g p ≠ r.1 ∧ r.1 ≠ φ.1 p := by grind
          exact mem_altOn_iff_fixes.2 ⟨by simp [distinct], by grind [Perm.mul_apply]⟩
        G.multiply (by grind [agrees φ, Perm.mul_apply, φ.1.injective.eq_iff, g.injective.eq_iff])
          ⟮G.shuffle _ (G.mem_upTo.1 listed).2 even ⟮free⟯, almost⟯

end Giant

end AnyHardCode.Advice
