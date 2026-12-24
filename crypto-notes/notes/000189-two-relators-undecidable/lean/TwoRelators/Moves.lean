import TwoRelators.Triviality

/-!
# Andrews–Curtis moves (Section 7)

Andrews and Curtis conjectured that their moves take every balanced presentation of the trivial group to the trivial
presentation. If they were right, no computable function bounds the number of moves, even with two generators.
-/

noncomputable section

namespace TwoRelators

open Complexity FreeGroup

/-- The two relators of a balanced presentation on two generators. -/
abbrev RelatorPair : Type := FreeGroup (Fin 2) × FreeGroup (Fin 2)

/-- A move inverts a relator, multiplies it by the other relator, or conjugates it by a generator or the inverse of one. -/
def moves : RelatorPair → List RelatorPair
  | (r, s) => [(r⁻¹, s), (r, s⁻¹), (r * s, s), (r, s * r)] ++
      [of 0, (of 0)⁻¹, of 1, (of 1)⁻¹].flatMap fun g => [(r ^ᶜ g, s), (r, s ^ᶜ g)]

/-- At most `n` moves lead to the presentation whose relators are the generators. -/
def TrivializedIn : ℕ → RelatorPair → Prop
  | 0, p => p = (of 0, of 1)
  | n + 1, p => ∃ q ∈ p :: moves p, TrivializedIn n q

/-- Moves do not change the group. -/
theorem TrivializedIn.trivial {n : ℕ} {r s : Word 2} (h : TrivializedIn n (.mk r, .mk s)) :
    Subsingleton (Presented [r, s]) := by
  have kills {G : Type} [Group G] (φ : FreeGroup (Fin 2) →* G) (n : ℕ) :
      ∀ p, TrivializedIn n p → φ p.1 = 1 ∧ φ p.2 = 1 → φ (of 0) = 1 ∧ φ (of 1) = 1 := by
    induction n with
    | zero => rintro _ rfl; exact id
    | succ n ih =>
      rintro p ⟨q, hq, h⟩ hp
      exact ih q h ((by simp [moves, hp] : ∀ q ∈ p :: moves p, φ q.1 = 1 ∧ φ q.2 = 1) q hq)
  exact subsingleton_iff_generators.2 <| Fin.forall_fin_two.2 <| kills (PresentedGroup.mk _) n _ h
    ⟨PresentedGroup.one_of_mem ⟨r, by simp, rfl⟩, PresentedGroup.one_of_mem ⟨s, by simp, rfl⟩⟩

/-- The four operations of Andrews and Curtis's paper, in which a relator is conjugated by any word. -/
inductive Operation : RelatorPair → RelatorPair → Prop
  | invert (r s) : Operation (r, s) (r⁻¹, s)
  | interchange (r s) : Operation (r, s) (s, r)
  | multiply (r s) : Operation (r, s) (r * s, s)
  | conjugate (r s g) : Operation (r, s) (g * r * g⁻¹, s)

/-- **The Andrews–Curtis conjecture for two generators,** as it is stated in their paper. -/
def AndrewsCurtisConjecture : Prop :=
  ∀ r s : FreeGroup (Fin 2), Subgroup.normalClosure {r, s} = ⊤ → Relation.ReflTransGen Operation (r, s) (of 0, of 1)

/-- The moves trivialize the same presentations as the four operations. -/
theorem exists_trivializedIn_iff {p : RelatorPair} :
    (∃ n, TrivializedIn n p) ↔ Relation.ReflTransGen Operation p (of 0, of 1) := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing p with
    | zero => exact h ▸ .refl
    | succ n ih =>
      obtain ⟨r, s⟩ := p
      obtain ⟨q, hq, h⟩ := h
      refine .trans ?_ (ih h)
      have second {s'} (h : Operation (s, r) (s', r)) : Relation.ReflTransGen Operation (r, s) (r, s') :=
        .head (.interchange ..) (.head h (.single (.interchange ..)))
      have conj (x y g) : Operation (x, y) (x ^ᶜ g, y) := by simpa [conj] using Operation.conjugate x y g⁻¹
      simp only [moves, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hq
      obtain rfl | (rfl | rfl | rfl | rfl) | ⟨g, -, rfl | rfl⟩ := hq
      exacts [.refl, .single (.invert ..), second (.invert ..), .single (.multiply ..), second (.multiply ..),
        .single (conj ..), second (conj ..)]
  · intro h
    have move {p q} (hq : q ∈ moves p) : (∃ n, TrivializedIn n q) → ∃ n, TrivializedIn n p :=
      fun ⟨n, h⟩ => ⟨n + 1, q, .tail _ hq, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head step _ ih =>
      cases step with
      | invert r s => exact move (by simp [moves]) ih
      | multiply r s => exact move (by simp [moves]) ih
      | interchange r s =>
        exact move (q := (r * s, s)) (by simp [moves]) <| move (q := (s⁻¹ * r⁻¹, s)) (by simp [moves]) <|
          move (q := (s⁻¹ * r⁻¹, r⁻¹)) (by simp [moves]) <| move (q := (s⁻¹ * r⁻¹, r)) (by simp [moves]) <|
          move (q := (s⁻¹, r)) (by simp [moves]) <| move (by simp [moves]) ih
      | conjugate r s g =>
        revert ih
        clear * - move
        induction g using FreeGroup.induction_on generalizing r
        next => simp
        next i => exact move (by fin_cases i <;> simp [moves, conj])
        next i _ => exact move (by fin_cases i <;> simp [moves, conj])
        next hg hg' => exact fun h => hg' r (hg _ (by simpa [mul_assoc] using h))

theorem AndrewsCurtisConjecture.trivialized (conjecture : AndrewsCurtisConjecture) {r s : Word 2}
    (h : Subsingleton (Presented [r, s])) : ∃ n, TrivializedIn n (.mk r, .mk s) :=
  exists_trivializedIn_iff.2 <| conjecture _ _ <| by
    simpa [Set.image_pair, Set.ofPred_or, Set.pair_comm] using QuotientGroup.subsingleton_iff.1 h

/-- One can try every sequence of at most `n` moves. -/
theorem isDecidable_trivializedIn : IsDecidable {x : ℕ × RelatorPair | TrivializedIn x.1 x.2} := by
  have search (n : ℕ) (l : List RelatorPair) :
      (of 0, of 1) ∈ (fun l => l.flatMap fun p => p :: moves p)^[n] l ↔ ∃ p ∈ l, TrivializedIn n p := by
    induction n generalizing l with
    | zero => simp [TrivializedIn]
    | succ n ih =>
      simp only [Function.iterate_succ_apply, ih, List.mem_flatMap, TrivializedIn]
      exact ⟨fun ⟨q, ⟨p, hp, hq⟩, h⟩ => ⟨p, hp, q, hq, h⟩, fun ⟨p, hp, q, hq, h⟩ => ⟨q, ⟨p, hp, hq⟩, h⟩⟩
  have : TuringComputable moves := by unfold moves; computable
  exact .congr (A := {x | (of 0, of 1) ∈ (fun l => l.flatMap fun p => p :: moves p)^[x.1] [x.2]}) (by computable)
    fun x => by simp only [Set.mem_ofPred_eq, search, List.mem_singleton, exists_eq_left]

/-- No computable number of moves is enough for every presentation of the trivial group. -/
theorem no_computable_bound_on_moves : ¬∃ bound : ℕ → ℕ, Computable bound ∧
    ∀ r s : Word 2, Subsingleton (Presented [r, s]) → TrivializedIn (bound (r.length + s.length)) (.mk r, .mk s) := by
  rintro ⟨bound, hbound, enough⟩
  replace hbound := hbound.turingComputable
  have decides : IsDecidable {p : Word 2 × Word 2 | Subsingleton (Presented [p.1, p.2])} :=
    isDecidable_trivializedIn.of_reduces ⟨fun p => (bound (p.1.length + p.2.length), .mk p.1, .mk p.2), by computable,
      fun p => ⟨enough p.1 p.2, TrivializedIn.trivial⟩⟩
  refine triviality_undecidable le_rfl (decides.of_reduces ⟨fun R => (R.val.getD 0 [], R.val.getD 1 []), by computable, ?_⟩)
  rintro ⟨R, h⟩
  obtain ⟨r, s, rfl⟩ := List.length_eq_two.1 h
  rfl

/-- **If the conjecture is true for two generators,** no computable function of the length bounds the number of moves that
a presentation needs, if it can be trivialized at all. -/
theorem no_computable_bound_of_conjecture (conjecture : AndrewsCurtisConjecture) :
    ¬∃ bound : ℕ → ℕ, Computable bound ∧
      ∀ (r s : Word 2) n, TrivializedIn n (.mk r, .mk s) → TrivializedIn (bound (r.length + s.length)) (.mk r, .mk s) :=
  fun ⟨bound, computable, enough⟩ =>
    no_computable_bound_on_moves ⟨bound, computable, fun r s h => (conjecture.trivialized h).elim (enough r s)⟩

/-- **If Problem 7.1 has a positive answer,** no algorithm decides whether moves can trivialize a presentation. -/
theorem trivializability_undecidable_of_positive
    (positive : ∀ k (R : List (Word k)), ∀ w ∈ wordProblem R, ∃ n, TrivializedIn n
      (balancedRelators (expN k) (balancedWord R w) 0, balancedRelators (expN k) (balancedWord R w) 1)) :
    ¬ComputablePred fun p : Word 2 × Word 2 => ∃ n, TrivializedIn n (.mk p.1, .mk p.2) := by
  obtain ⟨k, R, unsolvable⟩ := novikov_boone
  rw [computablePred_iff_isDecidable]
  refine not_isDecidable_of_reduction unsolvable (fun w => ((balancedRelators (expN k) (balancedWord R w) 0).toWord,
    (balancedRelators (expN k) (balancedWord R w) 1).toWord))
    (by computable [computable_balancedRelators R 0, computable_balancedRelators R 1]) fun w => ⟨fun hw => ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, mk_toWord] using positive k R w hw
  · exact fun ⟨_, h⟩ => testRelators_trivial_iff.1 h.trivial

/-- **A negative answer to Problem 7.1 would disprove the conjecture.** -/
theorem AndrewsCurtisConjecture.positive (conjecture : AndrewsCurtisConjecture) {k : ℕ} (R : List (Word k)) :
    ∀ w ∈ wordProblem R, ∃ n, TrivializedIn n
      (balancedRelators (expN k) (balancedWord R w) 0, balancedRelators (expN k) (balancedWord R w) 1) := fun _ hw => by
  simpa only [mk_toWord] using conjecture.trivialized (testRelators_trivial_iff.2 hw)

end TwoRelators
