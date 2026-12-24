import Shared.ProofSystems.Resolution
import Shared.ProofSystems.Derivation.Basic
/-!
# Resolution is sound and complete
-/
namespace ProofSystems
variable {V : Type} {Φ lines : CNF V} {A C : Clause V} {x : V → Bool}

@[simp] theorem Clause.not_holds_nil : ¬Clause.Holds ([] : Clause V) x := by simp [Clause.Holds]

@[simp] theorem Clause.holds_cons {l : Literal V} : Clause.Holds (l :: C) x ↔ x l.1 = l.2 ∨ C.Holds x := by
  simp only [Clause.Holds, List.mem_cons, exists_eq_or_imp]

theorem Clause.Holds.mono (h : A.Holds x) (hs : A ⊆ C) : C.Holds x := h.imp fun _ h => ⟨hs h.1, h.2⟩

namespace Resolution

theorem Infers.sound {ps : List (Clause V)} (h : Infers Φ ps C) (hx : Φ.Holds x) (hps : ∀ p ∈ ps, p.Holds x) :
    C.Holds x := by
  cases h with
  | clause h hs => exact (hx _ h).mono hs
  | weaken h => exact (hps _ (.head _)).mono h
  | resolve v hA hB =>
    have hA := (hps _ (.head _)).mono hA
    have hB := (hps _ (.tail _ (.head _))).mono hB
    cases hv : x v
    · simpa [hv] using hA
    · simpa [hv] using hB

/-- **Soundness.** -/
theorem Refutation.sound (h : Refutation Φ lines) : ¬Φ.Satisfiable := fun ⟨x, hx⟩ =>
  Clause.not_holds_nil (h.1.forall_mem (P := fun C => Clause.Holds C x) (fun _ _ hr => hr.sound hx) _ h.2)

/-- Suppose that every assignment which falsifies `C` falsifies a clause of `Φ` whose literals are in `C` or on the
variables `vs`. Then `C` is derived by trying all values of these variables. -/
private theorem derive_by_cases (vs : List V) (hvs : vs.Nodup) (C : Clause V) (hfresh : ∀ l ∈ C, l.1 ∉ vs)
    (hfalse : ∃ x, ¬C.Holds x)
    (h : ∀ x, ¬C.Holds x → ∃ A ∈ Φ, ¬A.Holds x ∧ ∀ l ∈ A, l ∈ C ∨ l.1 ∈ vs) :
    ∃ lines, Derivation (Infers Φ) lines ∧ C ∈ lines ∧ lines.length < 2 * 2 ^ vs.length := by
  classical
  induction vs generalizing C with
  | nil =>
    obtain ⟨x, hx⟩ := hfalse
    obtain ⟨A, hA, -, hsub⟩ := h x hx
    exact ⟨[C], Derivation.nil.cons (.clause hA fun l hl => by simpa using hsub l hl) (by simp), by simp, by simp⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hvs
    have branch (b : Bool) := ih hvs.2 ((v, b) :: C)
      (List.forall_mem_cons.2 ⟨hvs.1, fun l hl hm => hfresh l hl (.tail _ hm)⟩)
      (by
        obtain ⟨x, hx⟩ := hfalse
        refine ⟨fun u => if u = v then !b else x u, fun h => ?_⟩
        obtain h | ⟨l, hl, h⟩ := Clause.holds_cons.1 h
        · simp at h
        · have : l.1 ≠ v := fun e => hfresh l hl (by simp [e])
          exact hx ⟨l, hl, by simpa [this] using h⟩)
      (by
        intro x hx
        rw [Clause.holds_cons, not_or] at hx
        obtain ⟨A, hA, hAx, hsub⟩ := h x hx.2
        refine ⟨A, hA, hAx, fun ⟨u, c⟩ hl => ?_⟩
        have : x u ≠ c := fun e => hAx ⟨_, hl, e⟩
        have := hsub _ hl
        have := hx.1
        cases b <;> cases c <;> grind)
    obtain ⟨P, hP, hmemP, hlenP⟩ := branch true
    obtain ⟨Q, hQ, hmemQ, hlenQ⟩ := branch false
    refine ⟨C :: (P ++ Q), (hP.append hQ).cons (.resolve v (List.Subset.refl _) (List.Subset.refl _))
      (by simp [hmemP, hmemQ]), .head _, ?_⟩
    simp only [List.length_cons, List.length_append, Nat.pow_succ]; omega

/-- **Completeness.** An unsatisfiable CNF on `n` variables has a refutation with fewer than `2 · 2ⁿ` lines. -/
theorem exists_refutation_length_lt (hΦ : ¬Φ.Satisfiable) {vs : List V} (hvs : vs.Nodup)
    (hvars : ∀ C ∈ Φ, ∀ l ∈ C, l.1 ∈ vs) : ∃ lines, Refutation Φ lines ∧ lines.length < 2 * 2 ^ vs.length := by
  obtain ⟨lines, hd, hmem, hlen⟩ := derive_by_cases (Φ := Φ) vs hvs [] (by simp) ⟨fun _ => true, by simp⟩ fun x _ =>
    Classical.byContradiction fun h => hΦ ⟨x, fun A hA => Classical.byContradiction fun hx =>
      h ⟨A, hA, hx, fun l hl => .inr (hvars A hA l hl)⟩⟩
  exact ⟨lines, ⟨hd, hmem⟩, hlen⟩

private theorem exists_nodup_superset (l : List V) : ∃ vs : List V, vs.Nodup ∧ l ⊆ vs := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons v l ih =>
    obtain ⟨vs, hvs, hs⟩ := ih
    by_cases h : v ∈ vs
    · exact ⟨vs, hvs, List.cons_subset.2 ⟨h, hs⟩⟩
    · exact ⟨v :: vs, List.nodup_cons.2 ⟨h, hvs⟩, List.cons_subset_cons _ hs⟩

theorem refutable_iff : (∃ lines, Refutation Φ lines) ↔ ¬Φ.Satisfiable := by
  refine ⟨fun ⟨_, h⟩ => h.sound, fun h => ?_⟩
  obtain ⟨vs, hvs, hs⟩ := exists_nodup_superset (Φ.flatten.map Prod.fst)
  exact (exists_refutation_length_lt h hvs fun C hC l hl =>
    hs (List.mem_map_of_mem (List.mem_flatten_of_mem hC hl))).imp fun _ h => h.1

end Resolution
end ProofSystems
