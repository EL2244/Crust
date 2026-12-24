import MatrixMortality.SL3.Graph
import MatrixMortality.SL3.Free
import MatrixMortality.Background.Semigroups

/-!
# Removing the graph (Section 7.4)

Each label is wrapped in two matrices `γ` that name the ends of its edge. There are no relations among the wrappers and
the shears, so a stray wrapper is visible in the linear part of a product, unless it belongs to a stretch that
multiplies to the identity and can be deleted.
-/

namespace MatrixMortality.SL3

open Complexity
open FreeGroup hiding map_mul map_inv

variable {M : CounterMachine 2} {s t : Vertex M} {π l : List (Edge (Vertex M) Factor)} {v : Fin 2 → ℤ}

/-! ## The generators -/

/-- The member of the free basis that is assigned to a vertex. -/
noncomputable def index (s : Vertex M) : Bool ⊕ ℕ := .inr (Fintype.equivFin _ s)

theorem index_inj : index s = index t ↔ s = t := by simp [index, Fin.val_inj]

/-- The wrapper `γ_s` of a vertex. -/
noncomputable def wrapper (s : Vertex M) : Affine := .inr (basis (index s))

theorem linear_wrapper : linear (wrapper s) = basis (index s) := rfl

/-- The generator `γ_p⁻¹ λ γ_{p'}` of an edge `p → p'` with the label `λ`. -/
noncomputable def generator (e : Edge (Vertex M) Factor) : Affine := (wrapper e.src)⁻¹ * e.label.value * wrapper e.dst

variable (M) in
/-- The target `γ_start⁻¹ (I, v) γ_end`. For `v = 6 · 2^n e₁` this is `τ`. -/
noncomputable def target (v : Fin 2 → ℤ) : Affine :=
  (wrapper (.start : Vertex M))⁻¹ * shift v * wrapper (.finish : Vertex M)

/-- Along a path the wrappers cancel. -/
theorem prod_generator (h : IsPath (Graph M) s π t) : (π.map generator).prod = (wrapper s)⁻¹ * label π * wrapper t := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [ih, generator, mul_assoc]

/-! ## The linear part of a path -/

/-- The word in `R₁^K` and `R₂^K` that the linear parts of the labels spell. -/
def word (π : List (Edge (Vertex M) Factor)) : List (Bool × Bool) := π.map (·.label.letter)

theorem linear_label (π : List (Edge (Vertex M) Factor)) : linear (label π) = lift (R · 400) (mk (word π)) := by
  induction π with
  | nil => rfl
  | cons e π ih =>
    rw [label_cons, map_mul, ih, Factor.linear_value]
    simp only [word, List.map_cons, lift_mk_eq_evalWord, evalWord_cons]
    rcases e.label.letter with ⟨i, _ | _⟩ <;> simp [R_inv]

/-- The letter by which a vertex is entered. Any letter that does not cancel `C₀` will do for `start`. -/
@[simp] def Vertex.entered : Vertex M → Bool × Bool
  | .c _ j => (!j, !j) | .a _ j _ => (!j, true) | .b _ j => (j, true) | _ => (true, true)

/-- A path that avoids the end spells a reduced word. -/
theorem isReduced_word (h : IsPath (Graph M) s π t) (avoids : t ≠ .finish) :
    s ≠ .finish ∧ IsReduced (s.entered :: word π) := by
  induction h with
  | nil => exact ⟨avoids, .singleton⟩
  | cons he _ ih => cases he <;> first | exact absurd rfl (ih avoids).1 | simpa [word] using (ih avoids).2

/-- A closed path whose word cancels is empty or consists of loops at the end. So its label is the identity. -/
theorem label_eq_one (h : IsPath (Graph M) s π s) (cancels : mk (word π) = 1) : label π = 1 := by
  by_cases atEnd : s = .finish
  · subst atEnd
    have still : translation (label π) = 0 := Spells.remains ⟨π, h, rfl⟩
    rw [← shift_mul_linear (label π), still, linear_label, cancels]
    simp [shift]
  · obtain rfl := List.map_eq_nil_iff.1 ((isReduced_word h atEnd).2.tail.eq_of_mk_eq .nil cancels)
    rfl

/-! ## The linear part of an arbitrary product -/

/-- No nonempty stretch of the sequence multiplies to the identity. -/
def Irredundant (l : List (Edge (Vertex M) Factor)) : Prop := ∀ π, π <:+: l → π ≠ [] → (π.map generator).prod ≠ 1

/-- A shortest sequence of edges with a given product is irredundant. -/
theorem exists_irredundant (l : List (Edge (Vertex M) Factor)) :
    ∃ l' ⊆ l, (l'.map generator).prod = (l.map generator).prod ∧ Irredundant l' := by
  induction length : l.length using Nat.strong_induction_on generalizing l with | _ n ih =>
  by_cases h : Irredundant l
  · exact ⟨l, List.Subset.refl l, rfl, h⟩
  simp only [Irredundant, not_forall, not_not] at h
  obtain ⟨π, ⟨a, b, rfl⟩, nonempty, one⟩ := h
  obtain ⟨l', sub, eq, irredundant⟩ := ih _ (by simpa [← length, List.length_pos_iff]) (a ++ b) rfl
  exact ⟨l', List.Subset.trans sub (by simp), by simp [eq, one], irredundant⟩

/-- In a reduced word, a path from `s` to `t` contributes `γ_s⁻¹ h γ_t`, unless it multiplies to the identity. -/
theorem exists_reduced_piece (h : IsPath (Graph M) s π t) (ne : (π.map generator).prod ≠ 1)
    {rest : List ((Bool ⊕ ℕ) × Bool)} (reduced : IsReduced ((index t, true) :: rest)) :
    ∃ w, IsReduced ((index s, false) :: (w ++ (index t, true) :: rest)) ∧
      evalWord basis ((index s, false) :: (w ++ (index t, true) :: rest)) =
        linear (π.map generator).prod * evalWord basis rest := by
  obtain ⟨w, hw, eq⟩ := exists_isReduced (mk (word π))
  refine ⟨w.map fun a => (.inl a.1, a.2), ?_, ?_⟩
  · have tail : IsReduced (w.map (fun a => (.inl a.1, a.2)) ++ (index t, true) :: rest) :=
      List.isChain_append.2 ⟨(List.isChain_map _).2 (by simpa [FreeGroup.IsReduced] using hw), reduced, by simp [index]⟩
    cases w with
    | cons a w => exact isReduced_cons_cons.2 ⟨by simp [index], tail⟩
    | nil =>
      refine isReduced_cons_cons.2 ⟨fun closed => ?_, tail⟩
      obtain rfl := index_inj.1 closed
      simp [prod_generator h, label_eq_one h eq.symm] at ne
  · have middle : evalWord basis (w.map fun a => (.inl a.1, a.2)) = linear (label π) := by
      rw [linear_label, ← eq, ← lift_mk_eq_evalWord, ← map.mk, lift_map]
      rfl
    simp only [prod_generator h, map_mul, map_inv, linear_wrapper]
    simp [middle, wrapper, mul_assoc]

/-- **The left side of (7.11) is a reduced word.** If it has only two letters, the sequence is a single path. -/
theorem exists_reduced (h : Cut (Graph M) s l t) (irredundant : Irredundant l) :
    ∃ w, IsReduced ((index s, false) :: w) ∧ evalWord basis ((index s, false) :: w) = linear (l.map generator).prod ∧
      ∀ t', w = [(index t', true)] → IsPath (Graph M) s l t' := by
  induction h with
  | @path s t π path nonempty =>
    obtain ⟨w, reduced, value⟩ := exists_reduced_piece path (irredundant _ (List.infix_refl _) nonempty) .singleton
    refine ⟨_, reduced, value.trans (mul_one _), fun t' eq => ?_⟩
    obtain rfl : t = t' := by simpa [index_inj] using congrArg List.getLast? eq
    exact path
  | @jump s t s' _ π l path nonempty stray _ ih =>
    obtain ⟨w', reduced', value', -⟩ := ih fun π' h => irredundant π' (h.trans (List.suffix_append π l).isInfix)
    obtain ⟨w, reduced, value⟩ := exists_reduced_piece path (irredundant _ (List.prefix_append π l).isInfix nonempty)
      (isReduced_cons_cons.2 ⟨fun eq => absurd (index_inj.1 eq) stray, reduced'⟩)
    refine ⟨_, reduced, by rw [value, value']; simp, fun t' eq => ?_⟩
    have := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega

/-- **The graph can be removed.** The target is a product of the generators if and only if some path from the start to
the end has the label `(I, v)`. -/
theorem target_mem_iff :
    target M v ∈ Subsemigroup.closure (generator '' Graph M) ↔ Spells (.start : Vertex M) (shift v) .finish := by
  rw [mem_closure_image]
  refine ⟨?_, fun ⟨π, path, eq⟩ => ⟨π, by rintro rfl; simp at path, path.mem, by rw [prod_generator path, eq, target]⟩⟩
  -- The linear part of the target has only one reduced word.
  have unique {w} (reduced : IsReduced w) (value : evalWord basis w = linear (target M v)) :
      w = [(index (.start : Vertex M), false), (index (.finish : Vertex M), true)] :=
    reduced.eq_of_mk_eq (by simp [index_inj]) (basis_free (value.trans (by simp [target]; rfl)))
  rintro ⟨l₀, -, mem, product⟩
  obtain ⟨l, sub, eq, irredundant⟩ := exists_irredundant l₀
  rw [product] at eq
  have nonempty : l ≠ [] := by
    rintro rfl
    cases unique .nil (by simp [← eq])
  obtain ⟨w, reduced, value, single⟩ := exists_reduced (cut_of_mem nonempty fun e he => mem e (sub he)) irredundant
  obtain ⟨first, second⟩ := List.cons.inj (unique reduced (eq ▸ value))
  have path := index_inj.1 (congrArg Prod.fst first) ▸ single _ second
  exact ⟨l, path, by simpa [prod_generator path, target] using eq⟩

end MatrixMortality.SL3
