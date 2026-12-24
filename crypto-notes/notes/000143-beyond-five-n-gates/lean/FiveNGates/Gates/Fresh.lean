import FiveNGates.Gates.GoodRegions

/-!
# Arguments that look at a new parity of the input (Sections 9.2 and 9.3)

We go through the arguments of the AND gates in order, and call one *fresh* if the earlier ones do not determine it.
Everything between the AND gates is affine, so an argument is fresh exactly when its linear part is new, and the number
of fresh arguments is the paper's dimension `F`. We need only two consequences. If few arguments are fresh, the parties
can afford to announce them all. And a fresh argument is a fair coin, since by superposition the change that flips it on
one input flips it on every input.
-/

noncomputable section

namespace FiveNGates.Circuit

open Finset Classical

variable {n : ℕ} {D : Drawing n} (C : Circuit D) {t t' δ : BitString n} {g : D.Gate} {d : F2 × F2}

/-- The arguments of AND gates before the time `m` have the same values on the two inputs. -/
def AgreeBefore (m : ℕ) (t t' : BitString n) : Prop := ∀ w, C.IsAnd (D.head w) → D.time w < m → C.val t' w = C.val t w

/-- An argument of an AND gate that the earlier ones do not determine. -/
def IsFresh (w : D.Wire) : Prop := C.IsAnd (D.head w) ∧ ∃ t t', C.AgreeBefore (D.time w) t t' ∧ C.val t' w ≠ C.val t w

/-- The number `F` of fresh arguments. -/
def freshCount : ℝ := ∑ w, ind (C.IsFresh w)

/-- The number `W` of the arguments of AND gates that do not come straight from an AND gate. -/
def externalCount : ℝ := ∑ w, ind (C.IsAnd (D.head w) ∧ ¬C.IsAnd (D.tail w))

/-- The number of wires between two AND gates. -/
def childCount : ℝ := ∑ w, ind (C.IsAnd (D.head w) ∧ C.IsAnd (D.tail w))

theorem agreeBefore_of_fresh (h : ∀ w, C.IsFresh w → C.val t' w = C.val t w) (m : ℕ) : C.AgreeBefore m t t' := by
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  exact fun w and lt => by_contra fun ne => ne (h w ⟨and, t, t', ih _ lt, ne⟩)

/-- **Lemma 9.1.** If `F ≤ (1 - η) n`, then a party can give away all the arguments of AND gates. -/
theorem isTerse_of_few_fresh (few : C.freshCount ≤ n - n / 10 ^ 6) (μ : Law (BitString n)) :
    C.IsTerse {v | ¬C.IsAnd v} μ := by
  let record (t : BitString n) : ({w // C.IsFresh w} → F2) × F2 := (fun w => C.val t w, C.val t D.output)
  have determines : (C.view (D.exposed {v | ¬C.IsAnd v})).FactorsThrough record := fun t' t same => by
    simp only [record, Prod.mk.injEq, funext_iff, Subtype.forall] at same
    exact C.view_eq_iff.2 fun w h => h.elim (· ▸ same.2) fun and =>
      C.agreeBefore_of_fresh same.1 _ w (not_not.1 and) (Nat.lt_succ_self _)
  obtain ⟨decode, view⟩ := (Function.factorsThrough_iff _).1 determines
  refine ⟨univ, (μ.pr_eq_zero (by simp)).trans_le (by positivity), ?_⟩
  grw [view, ← image_image, card_image_le, card_le_univ]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two (add_le_add few le_rfl))
  simp [freshCount, sum_ind, Real.rpow_add, Fintype.card_subtype]

/-! ## Flips -/

/-- Adding `δ` to the input adds `d` to the arguments of `g`, and leaves the earlier AND gates as they are. -/
def IsFlip (g : D.Gate) (δ : BitString n) (d : F2 × F2) : Prop :=
  ∀ t, C.AgreeBefore (D.time (D.arg g false)) t (t + δ) ∧
    ∀ i, C.val (t + δ) (D.arg g i) = C.val t (D.arg g i) + bif i then d.2 else d.1

/-- The flips of a gate form a group, whose dimension is the paper's rank. -/
def flips (g : D.Gate) : Finset (F2 × F2) := {d | ∃ δ, C.IsFlip g δ d}

theorem mem_flips : d ∈ C.flips g ↔ ∃ δ, C.IsFlip g δ d := by simp [flips]

theorem zero_mem_flips : 0 ∈ C.flips g := C.mem_flips.2 ⟨0, fun t => by simp [AgreeBefore]⟩

variable {C}

theorem add_mem_flips {d' : F2 × F2} (h : d ∈ C.flips g) (h' : d' ∈ C.flips g) : d + d' ∈ C.flips g := by
  obtain ⟨δ, h⟩ := C.mem_flips.1 h
  obtain ⟨δ', h'⟩ := C.mem_flips.1 h'
  refine C.mem_flips.2 ⟨δ + δ', fun t => ⟨fun w and lt => ?_, fun i => ?_⟩⟩
  · rw [← add_assoc, (h' _).1 w and lt, (h t).1 w and lt]
  · rw [← add_assoc, (h' _).2, (h t).2, add_assoc]
    cases i <;> rfl

theorem IsFlip.val_earlier (h : C.IsFlip g δ d) {c : D.Gate} (and : C.IsAnd (.gate c))
    (earlier : D.place (.gate c) < D.place (.gate g)) (t : BitString n) (i : Bool) :
    C.val (t + δ) (D.arg c i) = C.val t (D.arg c i) :=
  (h t).1 _ (by rwa [D.head_arg]) (Drawing.time_lt_of_place_lt (by simpa))

/-- A flip does not change an argument that comes from an AND gate. -/
theorem flip_eq_zero_of_child (h : d ∈ C.flips g) {i : Bool} (child : C.IsAnd (D.tail (D.arg g i))) :
    (bif i then d.2 else d.1) = 0 := by
  obtain ⟨δ, h⟩ := C.mem_flips.1 h
  obtain ⟨c, tail, and⟩ := child.exists_gate
  have changed := (h 0).2 i
  have earlier := D.place_lt (D.arg g i)
  rw [tail, D.head_arg] at earlier
  simp only [Drawing.tail_eq_gate.1 tail, val_gate, h.val_earlier and earlier] at changed
  exact add_left_cancel (changed.symm.trans (add_zero _).symm)

/-- A change that goes unnoticed before `g` on one input does so on every input, and always has the same effect on
`g`. -/
theorem AgreeBefore.mem_flips (h : C.AgreeBefore (D.time (D.arg g false)) t t') :
    (C.val t (D.arg g false) + C.val t' (D.arg g false), C.val t (D.arg g true) + C.val t' (D.arg g true)) ∈
      C.flips g := by
  have shift (s : BitString n) {w} (before : D.place (D.head w) ≤ D.place (.gate g)) :
      C.val (s + (t + t')) w = C.val s w + (C.val t w + C.val t' w) := by
    rw [add_comm s, add_comm (C.val s w)]
    exact C.val_superpose fun c and lt i =>
      .inl (h _ (by rwa [D.head_arg]) (Drawing.time_lt_of_place_lt (by simpa using lt.trans_le before)))
  refine C.mem_flips.2 ⟨t + t', fun s => ⟨fun w and lt => ?_, fun i => ?_⟩⟩
  · rw [shift s (not_lt.1 fun later => lt_asymm lt (Drawing.time_lt_of_place_lt (by simpa))), h w and lt,
      CharTwo.add_self_eq_zero, add_zero]
  · cases i <;> exact shift s (by simp)

theorem IsFresh.first (h : C.IsFresh (D.arg g false)) : ∃ d ∈ C.flips g, d.1 ≠ 0 := by
  obtain ⟨-, t, t', agree, ne⟩ := h
  exact ⟨_, agree.mem_flips, (Complexity.F2.add_eq_one_iff.2 ne.symm).trans_ne (by decide)⟩

theorem IsFresh.second (h : C.IsFresh (D.arg g true)) : (0, 1) ∈ C.flips g := by
  obtain ⟨and, t, t', agree, ne⟩ := h
  have order : D.time (D.arg g false) < D.time (D.arg g true) := by simp [D.time_arg]
  have flip := AgreeBefore.mem_flips (g := g) fun w and lt => agree w and (lt.trans order)
  rwa [agree _ (by simpa using and) order, CharTwo.add_self_eq_zero, Complexity.F2.add_eq_one_iff.2 ne.symm] at flip

end FiveNGates.Circuit
