import DenseCNF.ConstantDensity.Deletion
import Shared.ProofSystems.Algebraic.AlekhnovichRazborov
/-!
# Variables that an expanding formula can do without (Section 12.3)

Lemma 12.2 needs many sets of `d` variables whose deletion leaves the formula hard for polynomial calculus. We take the
sets whose deletion preserves Hall's condition on small sets of clauses.

The damage done by deleting `T` is confined to a closure of `T`, which has at most `21 |T|` variables. Any variable
outside the closure can be deleted next, so the family is large. The clauses inside the closure can be satisfied, and
the others still expand, so the theorem of Alekhnovich and Razborov applies.
-/
noncomputable section
namespace DenseCNF.Sparse
open ProofSystems PolynomialCalculus Finset
open scoped List
variable {n s d : ℕ} {Φ R R' : CNF (Fin n)} {T X : Finset (Fin n)}

/-- Any `j ≤ s` clauses contain `j` variables outside `T`. -/
def Dispensable (Φ : CNF (Fin n)) (s : ℕ) (T : Finset (Fin n)) : Prop :=
  ∀ R : CNF (Fin n), R <+ Φ → R.length ≤ s → R.length ≤ #(R.vars \ T)

/-- Any `j ≤ s` clauses that do not lie within `X` contain `5 j / 3` variables outside it. -/
def Closed (Φ : CNF (Fin n)) (s : ℕ) (X : Finset (Fin n)) : Prop :=
  ∀ R : CNF (Fin n), R <+ Φ → R.length ≤ s → (∀ C ∈ R, ¬C.vars ⊆ X) → 5 * R.length ≤ 3 * #(R.vars \ X)

theorem vars_subset_iff : R.vars ⊆ X ↔ ∀ C ∈ R, C.vars ⊆ X := by simp [CNF.vars, biUnion_subset]

theorem vars_mono (h : R <+ R') : R.vars ⊆ R'.vars :=
  vars_subset_iff.2 fun C hC => vars_subset_iff.1 Subset.rfl C (h.subset hC)

/-! ## The closure -/

/-- The clauses all of whose variables are in `X`. -/
def within (X : Finset (Fin n)) (Φ : CNF (Fin n)) : CNF (Fin n) := Φ.filter (·.vars ⊆ X)

/-- The other clauses. -/
def beyond (X : Finset (Fin n)) (Φ : CNF (Fin n)) : CNF (Fin n) := Φ.filter fun C => !decide (C.vars ⊆ X)

theorem vars_within : (within X Φ).vars ⊆ X := by simp [vars_subset_iff, within]

theorem length_eq_within_add_beyond (X : Finset (Fin n)) (Φ : CNF (Fin n)) :
    Φ.length = (within X Φ).length + (beyond X Φ).length := List.length_eq_length_filter_add _

/-- By expansion, few clauses lie within a small set of variables. -/
theorem length_within_le (expands : Φ.Expands (2 * s) (7 / 4)) (hs : 0 < s) (small : #X ≤ 2 * s) :
    7 * (within X Φ).length ≤ 4 * #X := by
  let R : CNF (Fin n) := (within X Φ).take (2 * s)
  have length : R.length = min (2 * s) (within X Φ).length := List.length_take
  have many := expands R ((List.take_sublist _ _).trans List.filter_sublist) (mod_cast List.length_take_le _ _)
  have : 7 * R.length ≤ 4 * #R.vars := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  have : #R.vars ≤ #X := card_le_card ((vars_mono (List.take_sublist _ _)).trans vars_within)
  omega

theorem length_within_add_le {Y : Finset (Fin n)} (sub : R <+ Φ) (hXY : X ⊆ Y)
    (new : ∀ C ∈ R, ¬C.vars ⊆ X ∧ C.vars ⊆ Y) : (within X Φ).length + R.length ≤ (within Y Φ).length := by
  have old : within X (within Y Φ) = within X Φ :=
    List.filter_filter.trans (List.filter_congr fun C _ => by simpa using fun h => h.trans hXY)
  have added : beyond X (within Y R) = R := by simpa [beyond, within] using new
  rw [length_eq_within_add_beyond X (within Y Φ), old, ← added]
  exact Nat.add_le_add_left ((sub.filter _).filter _).length_le _

/-- A small set of variables lies in a small closed set. -/
theorem exists_closed (expands : Φ.Expands (2 * s) (7 / 4)) (small : 63 * #T < s) :
    ∃ X, T ⊆ X ∧ #X ≤ 21 * #T ∧ Closed Φ s X := by
  -- Take the largest set that adds to `T` at most `5 / 3` variables for each clause within it.
  obtain ⟨X, hX, largest⟩ := exists_max_image
    {X : Finset (Fin n) | T ⊆ X ∧ #X ≤ 2 * s ∧ 3 * #X ≤ 3 * #T + 5 * (within X Φ).length} card ⟨T, by simp; omega⟩
  simp only [mem_filter, mem_univ, true_and] at hX largest
  obtain ⟨contains, fits, paid⟩ := hX
  have few := length_within_le expands (by omega) fits
  refine ⟨X, contains, by omega, fun R sub short outside => ?_⟩
  by_contra! crowded
  have size : #(R.vars \ X) + #X = #(R.vars ∪ X) := card_sdiff_add_card _ _
  have more := length_within_add_le (X := X) (Y := R.vars ∪ X) sub subset_union_right fun C hC =>
    ⟨outside C hC, vars_subset_iff.1 subset_union_left C hC⟩
  have := largest (R.vars ∪ X) ⟨contains.trans subset_union_right, by omega, by omega⟩
  obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos (l := R) (by omega)
  exact outside C hC (vars_subset_iff.1 (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))) C hC)

/-! ## There are many dispensable sets -/

/-- A variable outside the closure is dispensable too. -/
theorem Dispensable.insert (hT : Dispensable Φ s T) (closed : Closed Φ s X) (contains : T ⊆ X) {v : Fin n}
    (hv : v ∉ X) : Dispensable Φ s (insert v T) := by
  intro R sub short
  have hall := hT (within X R) (List.filter_sublist.trans sub) ((List.length_filter_le _ _).trans short)
  have spare := closed (beyond X R) (List.filter_sublist.trans sub) ((List.length_filter_le _ _).trans short)
    (by simp [beyond])
  have split := length_eq_within_add_beyond X R
  have lost := pred_card_le_card_erase (s := (beyond X R).vars \ X) (a := v)
  have together : #((within X R).vars \ T) + #(((beyond X R).vars \ X).erase v) ≤ #(R.vars \ Insert.insert v T) := by
    have : (within X R).vars ⊆ X := vars_within
    have : (within X R).vars ⊆ R.vars := vars_mono List.filter_sublist
    have : (beyond X R).vars ⊆ R.vars := vars_mono List.filter_sublist
    rw [← card_union_of_disjoint (disjoint_left.2 (by grind))]
    exact card_le_card (by grind)
  omega

open Classical in
/-- The dispensable sets of `d` variables. -/
def dispensableSets (Φ : CNF (Fin n)) (s d : ℕ) : Finset (Finset (Fin n)) := {T | #T = d ∧ Dispensable Φ s T}

theorem mem_dispensableSets : T ∈ dispensableSets Φ s d ↔ #T = d ∧ Dispensable Φ s T := by simp [dispensableSets]

/-- Each dispensable set of `d` variables has `n - 21 d` extensions, and each extension arises at most `d + 1` times. -/
theorem card_dispensableSets_succ (expands : Φ.Expands (2 * s) (7 / 4)) (small : 63 * d < s) :
    #(dispensableSets Φ s d) * (n - 21 * d) ≤ #(dispensableSets Φ s (d + 1)) * (d + 1) := by
  choose! closure contains size closed using fun T (hT : #T = d) => exists_closed (T := T) expands (hT ▸ small)
  calc _ ≤ #((dispensableSets Φ s d).sigma fun T => (closure T)ᶜ) := by
        rw [card_sigma]
        refine card_nsmul_le_sum _ _ _ fun T hT => ?_
        obtain rfl := (mem_dispensableSets.1 hT).1
        rw [card_compl, Fintype.card_fin]
        exact Nat.sub_le_sub_left (size T rfl) n
    _ ≤ #((dispensableSets Φ s (d + 1)).sigma fun T => T) := by
        refine card_le_card_of_surjOn (fun p => ⟨p.1.erase p.2, p.2⟩) fun ⟨T, v⟩ h => ?_
        simp only [mem_coe, mem_sigma, mem_dispensableSets, mem_compl] at h
        obtain ⟨⟨card, hT⟩, hv⟩ := h
        have new : v ∉ T := fun h => hv (contains T card h)
        have extended := hT.insert (closed T card) (contains T card) hv
        exact ⟨⟨insert v T, v⟩, by simp [mem_dispensableSets, new, card, extended]⟩
    _ = _ := by rw [card_sigma, sum_const_nat fun T hT => (mem_dispensableSets.1 hT).1]

/-- **The family is large:** it has at least `(n - 21 d) ^ d / d!` members. -/
theorem le_card_dispensableSets (expands : Φ.Expands (2 * s) (7 / 4)) (small : 63 * d < s) :
    (n - 21 * d) ^ d ≤ #(dispensableSets Φ s d) * d.factorial := by
  induction d with
  | zero =>
    have empty : Dispensable Φ s ∅ := fun R sub short => by
      simpa using expands.mono (c' := 1) le_rfl (by norm_num) R sub (mod_cast by omega)
    simpa using ⟨∅, mem_dispensableSets.2 ⟨rfl, empty⟩⟩
  | succ d ih =>
    calc _ ≤ (n - 21 * d) ^ d * (n - 21 * d) := Nat.pow_le_pow_left (by omega) (d + 1)
      _ ≤ #(dispensableSets Φ s d) * (n - 21 * d) * d.factorial :=
        (Nat.mul_le_mul_right _ (ih (by omega))).trans_eq (mul_right_comm ..)
      _ ≤ _ := (Nat.mul_le_mul_right _ (card_dispensableSets_succ expands (by omega))).trans_eq (mul_assoc ..)

/-! ## Deleting a dispensable set leaves the formula hard -/

/-- By Hall's theorem, a few clauses can be satisfied without the variables of a dispensable set. -/
theorem Dispensable.satisfiable (hT : Dispensable Φ s T) (sub : R <+ Φ) (short : R.length ≤ s) :
    ∃ a : Fin n → Bool, ∀ C ∈ R, ∃ l ∈ C, l.1 ∉ T ∧ a l.1 = l.2 := by
  obtain ⟨own, distinct, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective fun C : {C // C ∈ R} => C.1.vars \ T).1
    fun S => by
      let R' : CNF (Fin n) := R.filter (· ∈ S.image Subtype.val)
      calc #S ≤ #R'.toFinset :=
            card_le_card_of_injOn _ (fun C hC => by simpa [R', C.2] using hC) Subtype.val_injective.injOn
        _ ≤ #(R'.vars \ T) := R'.toFinset_card_le.trans <|
            hT R' (List.filter_sublist.trans sub) ((List.length_filter_le _ _).trans short)
        _ ≤ _ := card_le_card fun v hv => by
            obtain ⟨_, chosen, hvC⟩ := CNF.mem_vars.1 (mem_sdiff.1 hv).1
            obtain ⟨C, hC, rfl⟩ := mem_image.1 (of_decide_eq_true (List.mem_filter.1 chosen).2)
            exact mem_biUnion.2 ⟨C, hC, mem_sdiff.2 ⟨hvC, (mem_sdiff.1 hv).2⟩⟩
  choose sign literal using fun C => Clause.mem_vars.1 (mem_sdiff.1 (mem C)).1
  exact ⟨Function.extend own sign default, fun C hC =>
    ⟨_, literal ⟨C, hC⟩, (mem_sdiff.1 (mem _)).2, distinct.extend_apply ..⟩⟩

/-- What is left of the clauses beyond a closed set has boundary variables. -/
theorem Closed.boundaryExpands (closed : Closed Φ s X) (width : Φ.WidthAtMost 3) :
    (delete X (beyond X Φ)).BoundaryExpands s (1 / 3) := by
  have expands : (delete X (beyond X Φ)).Expands s (5 / 3) := by
    intro _ shortened short
    obtain ⟨R, sub, rfl⟩ := List.sublist_map_iff.1 shortened
    rw [List.length_map] at short ⊢
    have : (5 * R.length : ℝ) ≤ 3 * #(CNF.vars R \ X) := mod_cast
      closed R (sub.trans List.filter_sublist) (mod_cast short) fun C hC => by
        simpa using (List.mem_filter.1 (sub.subset hC)).2
    rw [← delete, vars_delete]
    linarith
  exact (expands.boundaryExpands (widthAtMost_delete fun C hC => width C (List.mem_of_mem_filter hC))).mono le_rfl
    (by norm_num)

/-- **No `Φ_T` has a polynomial calculus refutation of low degree.** We satisfy the clauses within the closure of `T`,
and apply Theorem 12.1 (Alekhnovich and Razborov, `not_derives_one`) to the others. -/
theorem Dispensable.high_degree (K : Type) [Field K] (hT : Dispensable Φ s T) (width : Φ.WidthAtMost 3)
    (expands : Φ.Expands (2 * s) (7 / 4)) (small : 63 * #T < s) {D : ℕ} (hD : 3 ≤ D) (low : 6 * (D + 1) ≤ s) :
    ¬Derives K (delete T Φ) D 1 := by
  intro refutation
  obtain ⟨X, contains, size, closed⟩ := exists_closed expands small
  have few := length_within_le (X := X) expands (by omega) (by omega)
  obtain ⟨a, satisfies⟩ := hT.satisfiable (R := within X Φ) List.filter_sublist (by omega)
  have low' : (6 * (D + 1) : ℝ) ≤ s := mod_cast low
  refine not_derives_one (K := K) (d := D) (closed.boundaryExpands width) (mod_cast by omega) (by linarith) <|
    derives_restrict (T := X) refutation (widthAtMost_delete fun C hC => (width C hC).trans hD) a <|
      List.forall_mem_map.2 fun C hC => ?_
  by_cases inside : C.vars ⊆ X
  · obtain ⟨l, hl, kept, holds⟩ := satisfies C (by simp [within, hC, inside])
    exact .inl ⟨l, by simp [shorten, hl, kept], inside (Clause.mem_vars.2 ⟨l.2, hl⟩), holds⟩
  · refine .inr (List.mem_map.2 ⟨C, by simp [beyond, hC, inside], ?_⟩)
    simp only [shorten, List.filter_filter]
    exact List.filter_congr fun l _ => by grind

end DenseCNF.Sparse
