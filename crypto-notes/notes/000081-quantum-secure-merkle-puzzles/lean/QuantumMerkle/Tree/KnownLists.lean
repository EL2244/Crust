import QuantumMerkle.Tree.Entries
import QuantumMerkle.Tree.RandomLabels

/-! # The lists of a partial table, and what one more entry adds

A partial table holds the entries that an attacker has read. A new entry `σ` adds tuples only to the lists on the path from
its leaf to the root. The new tuples at height `h` are determined by the functions `f₀, …, f_{h-1}` of `σ`, and `f_h` gives
them random labels. Each of them yields a new tuple one level up for every known partner. -/

noncomputable section
namespace QuantumMerkle.Setup
open Finset
variable {ℓ h : ℕ} (S : Setup ℓ)

/-- The entries that an attacker has read. -/
abbrev PartialTable (h : ℕ) : Type := S.Position h → Option (Entry ℓ)

/-- A partial table with zeros in its gaps. Known tuples never look at them. -/
def fill (D : S.PartialTable h) : S.Table h := fun p => (D p).getD 0

/-- The known part `L_u(D, s)` of the list at the top of a subtree. -/
def knownList (D : S.PartialTable h) (s : Targets S.Label h) : Finset (S.Tuple h) :=
  {z ∈ S.list (S.fill D) s | ∀ j, (D (j, z j)).isSome}

/-- The number `N_u(D, a)` of its tuples that have the label `a`. -/
def labelCount (D : S.PartialTable h) (s : Targets S.Label h) (a : S.Label) : ℕ :=
  #{z ∈ S.knownList D s | S.label (S.restrict (S.fill D) z) = a}

theorem knownList_empty (s : Targets S.Label h) : S.knownList (fun _ => none) s = ∅ :=
  filter_eq_empty_iff.2 fun _ _ known => nomatch known 0

theorem mem_knownList_node {D : S.PartialTable (h + 1)} {a : S.Label} {child : Bool → Targets S.Label h}
    {z : S.Tuple (h + 1)} (side : Bool) : z ∈ S.knownList D (.node a child) ↔
      S.label (S.restrict (S.fill (S.below side D)) (z ∘ leafOf side)) +
        S.label (S.restrict (S.fill (S.below (!side) D)) (z ∘ leafOf (!side))) = a ∧
      ∀ side, z ∘ leafOf side ∈ S.knownList (S.below side D) (child side) := by
  simp only [knownList, mem_filter, mem_list_node, S.halfLabel_add _ _ side, forall_and, and_assoc]
  rw [forall_leaves]
  rfl

/-! ## One more entry -/

section
variable (D : S.PartialTable h) (s : Targets S.Label h) (p : S.Position h) (σ : Entry ℓ)

/-- The tuples `L⁺` that the entry `σ` at the position `p` adds to a list. -/
def newTuples : Finset (S.Tuple h) := {z ∈ S.knownList (Function.update D p (some σ)) s | z p.1 = p.2}

/-- The label of a new tuple. -/
def newLabel (z : S.Tuple h) : S.Label := S.affine σ z + S.labelWithout (S.fill D) p.1 z

theorem fill_update : S.fill (Function.update D p (some σ)) = Function.update (S.fill D) p σ :=
  Function.comp_update (Option.getD · 0) D p (some σ)

theorem label_of_new {z : S.Tuple h} (new : z p.1 = p.2) :
    S.label (S.restrict (S.fill (Function.update D p (some σ))) z) = S.newLabel D p σ z := by
  rw [newLabel, ← label_update, new, fill_update]

theorem labelCount_update (unread : D p = none) (a : S.Label) : S.labelCount (Function.update D p (some σ)) s a =
    S.labelCount D s a + #{z ∈ S.newTuples D s p σ | S.newLabel D p σ z = a} := by
  have old {z} (mem : z ∈ S.knownList D s) : z p.1 ≠ p.2 := fun new => by
    simpa [new, unread] using (mem_filter.1 mem).2 p.1
  have apart : Disjoint (S.knownList D s) (S.newTuples D s p σ) :=
    disjoint_left.2 fun z mem mem' => old mem (mem_filter.1 mem').2
  rw [labelCount, labelCount, ← card_union_of_disjoint (disjoint_filter_filter apart)]
  refine congrArg card (Finset.ext fun z => ?_)
  by_cases new : z p.1 = p.2
  · simp [newTuples, new, S.label_of_new D p σ new, mt old (not_not.2 new)]
  · have same (j) : Function.update D p (some σ) (j, z j) = D (j, z j) := Function.update_of_ne (by grind) ..
    have entries : S.restrict (S.fill (Function.update D p (some σ))) z = S.restrict (S.fill D) z :=
      funext fun j => by simp only [restrict, fill, same]
    simp [newTuples, new, knownList, mem_list, same, entries]

theorem card_knownList_update (unread : D p = none) :
    #(S.knownList (Function.update D p (some σ)) s) = #(S.knownList D s) + #(S.newTuples D s p σ) := by
  have total (Z : Finset (S.Tuple h)) (g : S.Tuple h → S.Label) : ∑ a, #{z ∈ Z | g z = a} = #Z :=
    (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  have summed := sum_congr (s₁ := univ) rfl fun a _ => S.labelCount_update D s p σ unread a
  unfold labelCount at summed
  simpa only [sum_add_distrib, total] using summed

theorem newTuples_redraw (lt : h < depth ℓ) (f : S.Affine h) :
    S.newTuples D s p (S.redraw lt σ f) = S.newTuples D s p σ := by
  ext z
  simp only [newTuples, knownList, mem_filter, fill_update, list_update_redraw]
  simp only [Function.update_apply, apply_ite Option.isSome, Option.isSome_some]

/-- Given the new tuples, their labels are uniform and rarely equal. So a bound that holds for any fixed set of tuples with
such labels holds for the new tuples on average. -/
theorem ex_new_le (lt : h < depth ℓ) (Φ : Finset (S.Tuple h) → (S.Tuple h → S.Label) → ℝ) {c : ℝ}
    (bound : ∀ Z μ, Scatters μ → μ.ex (Φ Z) ≤ c * (#Z : ℝ) ^ 2) :
    ((unif (Entry ℓ)).ex fun σ => Φ (S.newTuples D s p σ) (S.newLabel D p σ)) ≤
      c * (unif (Entry ℓ)).ex fun σ => (#(S.newTuples D s p σ) : ℝ) ^ 2 := by
  have scatters (offset : S.Tuple h → S.Label) : Scatters (law fun (f : S.Affine h) z => S.eval f z + offset z) := by
    refine ⟨fun z => S.law_eval_add z _, fun z z' ne => ?_⟩
    rw [Nat.card_eq_fintype_card, ← pr_eq_of_unif (S.law_eval_sub ne) (offset z' - offset z), pr_law]
    exact Law.pr_mono _ fun f eq => by linear_combination eq
  rw [S.ex_redraw lt, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun σ => ?_
  unfold newLabel
  simp only [newTuples_redraw, affine_redraw]
  exact bound _ _ (scatters _)

end

/-- A new tuple is a new tuple one level down together with a known partner. -/
theorem card_newTuples_node (D : S.PartialTable (h + 1)) (a : S.Label) (child : Bool → Targets S.Label h) (side : Bool)
    (j : Fin (2 ^ h)) (x : S.Label) (σ : Entry ℓ) : #(S.newTuples D (.node a child) (leafOf side j, x) σ) =
      ∑ z ∈ S.newTuples (S.below side D) (child side) (j, x) σ,
        S.labelCount (S.below (!side) D) (child (!side)) (a - S.newLabel (S.below side D) (j, x) σ z) := by
  simp only [labelCount, ← card_sigma]
  refine card_equiv ((halves side).trans (Equiv.sigmaEquivProd _ _).symm) fun z => ?_
  change _ ↔ (⟨z ∘ leafOf side, z ∘ leafOf (!side)⟩ : Σ _ : S.Tuple h, S.Tuple h) ∈ _
  simp only [mem_sigma, newTuples, mem_filter, S.mem_knownList_node side, Bool.forall_bool' side, below_update, below_not_update,
    eq_sub_iff_add_eq', Function.comp_apply]
  by_cases new : z (leafOf side j) = x
  · rw [S.label_of_new _ (j, x) σ (z := z ∘ leafOf side) new]
    tauto
  · simp only [new, and_false, false_and]

end QuantumMerkle.Setup
