import DenseCNF.ProofSearch.Formula
/-!
# The unsatisfiable case: no short refutation

If `F` has no solution, then the full tree of all assignments is a true refutation of it. Someone who sees only `s / 4`
nodes at a time can be shown pieces of that tree, and never notices that it does not fit.
-/
namespace DenseCNF.Search
open ProofSystems Finset Function Blocks
variable {n ℓ L : ℕ} {F : Address ℓ → Clause (Fin n)} {T : Finset (Node n ℓ)} {z : Node n ℓ → Cell n ℓ → Bool}

/-- The string of the child `e` of a node on level `i` that holds `α`. -/
def childString (i : ℕ) (α : Fin n → Bool) (e : Bool) : Fin n → Bool := fun k => if k = i then e else α k

/-- The paper's family `𝓗`: the nodes of `T`, with the contents `z`, look like pieces of the full tree. -/
structure Plausible (F : Address ℓ → Clause (Fin n)) (T : Finset (Node n ℓ)) (z : Node n ℓ → Cell n ℓ → Bool) :
    Prop where
  children : ∀ u ∈ T, ∀ u' ∈ T, ∀ e, u'.1.val = u.1 + 1 → pointer (z u) e = u'.2 →
    string (z u') = childString u.1 (string (z u)) e
  leaves : ∀ u ∈ T, u.1 = n → ¬(F (pointer (z u) false)).Holds (string (z u))
  distinct : ∀ u ∈ T, ∀ u' ∈ T, ∀ e e', u.1 < n → u'.1 < n → pointer (z u) e = pointer (z u') e' → u = u' ∧ e = e'

/-- At most one pointer leads to a new node `w`, so some string suits it. -/
theorem Plausible.exists_string (h : Plausible F T z) (w : Node n ℓ) :
    ∃ α, ∀ u ∈ T, ∀ e, w.1.val = u.1 + 1 → pointer (z u) e = w.2 → α = childString u.1 (string (z u)) e := by
  by_cases parent : ∃ u ∈ T, ∃ e, w.1.val = u.1 + 1 ∧ pointer (z u) e = w.2
  · obtain ⟨u, hu, e, above, points⟩ := parent
    refine ⟨childString u.1 (string (z u)) e, fun u' hu' e' above' points' => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.distinct u hu u' hu' e e' (by omega) (by omega) (points.trans points'.symm)
    rfl
  · exact ⟨default, fun u hu e above points => (parent ⟨u, hu, e, above, points⟩).elim⟩

/-- Each node of `T` uses up three addresses, so two fresh ones remain. -/
theorem exists_fresh_pointers (z : Node n ℓ → Cell n ℓ → Bool) (room : 3 * #T + 2 ≤ 2 ^ ℓ) :
    ∃ p : Bool → Address ℓ, Injective p ∧ ∀ e, ∀ u ∈ T, p e ≠ u.2 ∧ ∀ e', p e ≠ pointer (z u) e' := by
  let used := T.biUnion fun u => {u.2, pointer (z u) false, pointer (z u) true}
  have : #used ≤ #T * 3 := card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun _ _ => card_le_three)
  have : #usedᶜ = 2 ^ ℓ - #used := by simp [card_compl]
  obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.1 (show 1 < #usedᶜ by omega)
  simp only [used, mem_compl, mem_biUnion, mem_insert, mem_singleton] at hp hq
  refine ⟨fun e => if e then p else q, fun e e' => by grind, fun e u hu => ?_⟩
  rw [Bool.forall_bool]
  grind

/-- A new node gets the string that its parent demands. A leaf points to a clause that this string falsifies, and any
other node points to fresh addresses. -/
theorem Plausible.extend (h : Plausible F T z) (unsatisfiable : ∀ a, ∃ q, ¬(F q).Holds a) (room : 3 * #T + 2 ≤ 2 ^ ℓ)
    {w : Node n ℓ} (new : w ∉ T) : ∃ c, Plausible F (insert w T) (update z w c) := by
  obtain ⟨α, suits⟩ := h.exists_string w
  obtain ⟨p, leaf, inner⟩ : ∃ p : Bool → Address ℓ, (w.1 = n → ¬(F (p false)).Holds α) ∧
      (w.1 < n → Injective p ∧ ∀ e, ∀ u ∈ T, p e ≠ u.2 ∧ ∀ e', p e ≠ pointer (z u) e') := by
    by_cases is_leaf : w.1 = n
    · obtain ⟨q, hq⟩ := unsatisfiable α
      exact ⟨fun _ => q, fun _ => hq, by omega⟩
    · obtain ⟨p, hp⟩ := exists_fresh_pointers z room
      exact ⟨p, by omega, fun _ => hp⟩
  obtain ⟨c, rfl, rfl⟩ : ∃ c : Cell n ℓ → Bool, string c = α ∧ pointer c = p := ⟨Sum.elim α p.uncurry, rfl, rfl⟩
  have old : ∀ u ∈ T, update z w c u = z u := fun u hu => update_of_ne (ne_of_mem_of_not_mem hu new) ..
  refine ⟨c, ?_, ?_, ?_⟩ <;> simp only [forall_mem_insert, update_self]
  · have := h.children; grind
  · have := h.leaves; grind
  · have := h.distinct; grind

theorem plausible_extendible (unsatisfiable : ∀ a, ∃ q, ¬(F q).Holds a) (room : 4 * L ≤ 2 ^ ℓ) :
    Extendible L (Plausible F) where
  empty _ := ⟨by simp, by simp, by simp⟩
  restrict _ _ _ _ h sub same :=
    ⟨fun u hu u' hu' => same u hu ▸ same u' hu' ▸ h.children u (sub hu) u' (sub hu'),
      fun u hu => same u hu ▸ h.leaves u (sub hu),
      fun u hu u' hu' => same u hu ▸ same u' hu' ▸ h.distinct u (sub hu) u' (sub hu')⟩
  extend _ _ _ h small new := h.extend unsatisfiable (by omega) new

/-- Plausible nodes satisfy every clause that mentions only them. -/
theorem Plausible.holds {x : Var n ℓ → Bool} (h : Plausible F T (contents x)) :
    ∀ C ∈ formula F, (∀ l ∈ C, l.1.1 ∈ T) → C.Holds x := by
  have mentions {u : Node n ℓ} {t} (within : ∀ l ∈ differs (selectorBit u) t, l.1.1 ∈ T) : u ∈ T :=
    within _ (List.mem_ofFn.2 ⟨0, rfl⟩)
  refine forall_mem_formula.2 ⟨fun i v v' t t' e k b within => ?_, fun v q t l hl within => ?_⟩
  · simp only [pointerClause, List.forall_mem_append] at within
    refine holds_pointerClause.2 fun _ _ points hb => ?_
    rw [h.children _ (mentions within.1.1.1) _ (mentions within.1.1.2) e rfl points]
    simp [childString, hb, Fin.val_inj]
  · simp only [leafClause, List.forall_mem_append] at within
    exact holds_leafClause.2 fun _ points true_at => h.leaves _ (mentions within.1.1) rfl ⟨l, points ▸ hl, true_at⟩

/-- **Theorem 11.7 (b).** If `F` has no solution, then `Φ` needs size `2 ^ Ω((s / (n + ℓ)²) ^ (1/10))`. -/
theorem no_short_refutation (unsatisfiable : ∀ a, ∃ q, ¬(F q).Holds a) (room : 4 * L ≤ 2 ^ ℓ) :
    NeedsSize (formula F).toLinear (2 ^ ((L * (1 / 4) / (2 + 4 * (n + 2 * ℓ)) ^ 2 : ℝ) ^ (1 / 10 : ℝ) / 5)) := by
  simpa using (plausible_extendible unsatisfiable room).needsSize (fun _ => selected_stifling) (by norm_num)
    (by norm_num) fun _ _ h => h.holds

end DenseCNF.Search
