import SumsOfProducts.Referee.Moves

/-!
# Dividing a function between the referee and the team (Lemma 7.7)

A term has two degrees. The referee's move shrinks the first and may restore the second in full. A member's move shrinks
the second and retires the member. One of the two always applies, and they deal everything out before the team is used
up.
-/

noncomputable section

namespace SumsOfProducts.Referee

variable {g : ℕ}

/-! ## Counting the moves -/

theorem iterate_shrink_mul_le (pos : 0 < g) (d n : ℕ) : (shrink g)^[n] d * (g + n) ≤ d * g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ ih
    generalize (shrink g)^[n] d = a
    obtain zero | left : shrink g a = 0 ∨ shrink g a + (a / g + 1) = a := by rw [shrink]; omega
    · simp [zero]
    · have taken : shrink g a ≤ (a / g + 1) * (g + n) :=
        calc shrink g a ≤ a := Nat.sub_le _ _
          _ ≤ (a / g + 1) * g := by rw [mul_comm]; exact (Nat.lt_mul_div_succ a pos).le
          _ ≤ (a / g + 1) * (g + n) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      calc shrink g a * (g + (n + 1)) = shrink g a * (g + n) + shrink g a := by ring
        _ ≤ shrink g a * (g + n) + (a / g + 1) * (g + n) := Nat.add_le_add_left taken _
        _ = a * (g + n) := by rw [← add_mul, left]

/-- Shrinking `g` times halves a degree, so `g l` times remove a degree below `2 ^ l`. -/
theorem iterate_shrink_eq_zero (pos : 0 < g) {l d : ℕ} (h : d < 2 ^ l) : (shrink g)^[g * l] d = 0 := by
  induction l generalizing d with
  | zero => simpa using h
  | succ l ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    have half : (shrink g)^[g] d * 2 ≤ d :=
      Nat.le_of_mul_le_mul_right (by rw [mul_assoc, two_mul]; exact iterate_shrink_mul_le pos d g) pos
    exact ih (by omega)

/-- Read `Dealt r d t` as: the terms of degrees `d` and `t` can be dealt out if `r` more members may be retired. If `a`
moves remove the first degree and `b` moves remove the largest second degree, then `a b` members are enough. -/
theorem descent {Dealt : ℕ → ℕ → ℕ → Prop} {f : ℕ → ℕ} {top a b d : ℕ}
    (to_member : ∀ r t, Dealt r 0 t) (to_referee : ∀ r d, Dealt r d 0)
    (move : ∀ r d t, Dealt r (f d) top → Dealt r d (f t) → Dealt (r + 1) d t)
    (first : f^[a] d = 0) (second : f^[b] top = 0) : ∀ r ≥ a * b, Dealt r d top := by
  induction a generalizing d with
  | zero => exact fun r _ => (show d = 0 from first) ▸ to_member r top
  | succ a ih =>
    have run (n) : ∀ t, f^[n] t = 0 → ∀ r ≥ a * b + n, Dealt r d t := by
      induction n with
      | zero => exact fun t gone r _ => (show t = 0 from gone) ▸ to_referee r d
      | succ n rest =>
        intro t gone r enough
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        exact move r d t (ih first r (by omega)) (rest (f t) gone r (by omega))
    rw [Nat.succ_mul]
    exact run b top second

/-! ## Dealing out the terms -/

variable {Ω I J O O' : Type} [Fintype I] [Fintype J] [Fintype O] {k d t l : ℕ}

namespace Game

variable {G : Game Ω I J O O' k}

variable (G) in
/-- The terms of degrees `d` and `t` can be dealt out whenever `r` members are not yet retired. -/
def Dealt (r d t : ℕ) : Prop := ∀ R : Finset (Fin k), R.card + r ≤ k → G.terms R d t ≤ G.referee ⊔ ⨆ i, G.member i

/-- As long as `3 g ^ 2` members remain, one of the two moves applies. -/
theorem Dealt.move (hB : ExposingFraction g G.B) (hB' : ExposingFraction g G.B') (pos : 0 < g) {r : ℕ}
    (lower_y : G.Dealt (3 * g ^ 2 + r) (shrink (3 * g) d) (Fintype.card (I ⊕ O)))
    (lower_v : G.Dealt (3 * g ^ 2 + r) d (shrink (3 * g) t)) : G.Dealt (3 * g ^ 2 + (r + 1)) d t := by
  intro R room
  obtain heavy | light := le_total (3 * g * t) d
  · exact (referee_takes hB pos heavy).trans (sup_le le_sup_left (lower_y R (by omega)))
  have remaining : 3 * g ^ 2 < Rᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have few : g * (d / Rᶜ.card) ≤ t := Nat.le_of_mul_le_mul_left (c := 3 * g) (hc := by omega) <|
    calc 3 * g * (g * (d / Rᶜ.card)) = 3 * g ^ 2 * (d / Rᶜ.card) := by ring
      _ ≤ Rᶜ.card * (d / Rᶜ.card) := Nat.mul_le_mul_right _ remaining.le
      _ ≤ 3 * g * t := (Nat.mul_div_le _ _).trans light
  have degree : shrink g t ≤ shrink (3 * g) t :=
    Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.div_le_div_left (by omega) pos)) t
  refine (mul_le_mul' (mul_le_mul' le_rfl
    (polys_le_iSup_light G.y (F := Rᶜ) (Finset.card_pos.1 (by omega)) d)) le_rfl).trans ?_
  rw [Submodule.mul_iSup, Submodule.iSup_mul]
  refine iSup_le fun i => (member_takes hB' (Finset.mem_compl.1 i.2) few).trans
    (sup_le (le_sup_of_le_right (le_iSup G.member i.1)) ?_)
  have := Finset.card_insert_le i.1 R
  exact (mul_le_mul' le_rfl (polys_mono degree le_rfl)).trans (lower_v (insert i.1 R) (by omega))

theorem terms_le_parties (hB : ExposingFraction g G.B) (hB' : ExposingFraction g G.B') (pos : 0 < g)
    (team : 3 * g ^ 2 + (3 * g * l) ^ 2 ≤ k) (short_y : d < 2 ^ l) (short_v : Fintype.card (I ⊕ O) < 2 ^ l) :
    G.terms ∅ d (Fintype.card (I ⊕ O)) ≤ G.referee ⊔ ⨆ i, G.member i := by
  have to_member (r t) : G.Dealt (3 * g ^ 2 + r) 0 t := fun R room => by
    have : 0 < g ^ 2 := by positivity
    obtain ⟨i, active⟩ : Rᶜ.Nonempty := Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    exact (terms_le_member (Finset.mem_compl.1 active)).trans (le_sup_of_le_right (le_iSup G.member i))
  have to_referee (r d) : G.Dealt (3 * g ^ 2 + r) d 0 := fun R _ => le_sup_of_le_left terms_le_referee
  have dealt : G.Dealt (3 * g ^ 2 + (3 * g * l) ^ 2) d (Fintype.card (I ⊕ O)) :=
    descent (Dealt := fun r d t => G.Dealt (3 * g ^ 2 + r) d t) (f := shrink (3 * g)) (a := 3 * g * l) (b := 3 * g * l)
      to_member to_referee (fun _ _ _ lower_y lower_v => lower_y.move hB hB' pos lower_v)
      (iterate_shrink_eq_zero (by omega) short_y) (iterate_shrink_eq_zero (by omega) short_v) _ (sq (3 * g * l)).ge
  exact dealt ∅ (by rwa [Finset.card_empty, zero_add])

variable (G) in
theorem determined_le_terms [Finite Ω] :
    𝒟 (Set.range G.x ∪ ⋃ i, Set.range (G.y i)) ≤ G.terms ∅ (Fintype.card (Fin k × J)) (Fintype.card (I ⊕ O)) := by
  have in_v : Set.range G.x ⊆ Set.range G.v := Set.range_subset_iff.2 fun i => ⟨.inl i, rfl⟩
  rw [Set.union_comm, determined_union, ← range_uncurry, terms, mul_assoc]
  exact (mul_le_mul' (determined_range_le_polys (Function.uncurry G.y))
    ((determined_mono in_v).trans (determined_range_le_polys G.v))).trans
      (le_mul_of_one_le_left' (Submodule.one_le.2 one_mem_determined))

end Game

/-- **Lemma 7.7.** Two exposing maps divide every function, if the team has about `(3 g l) ^ 2` members, where `l` is
the logarithm of the lengths of the strings. -/
theorem divides_of_exposing {B : O → I → Fin k × J → 𝔽₂} {B' : O' → J → I ⊕ O → 𝔽₂}
    (hB : ExposingFraction g B) (hB' : ExposingFraction g B') (pos : 0 < g) (team : 3 * g ^ 2 + (3 * g * l) ^ 2 ≤ k)
    (short_y : Fintype.card (Fin k × J) < 2 ^ l) (short_v : Fintype.card (I ⊕ O) < 2 ^ l) : Divides B B' := by
  intro Ω _ x y w w'
  have dealt := (Game.determined_le_terms ⟨B, B', x, y, w, w'⟩).trans
    (Game.terms_le_parties (G := ⟨B, B', x, y, w, w'⟩) hB hB' pos team short_y short_v)
  simpa only [Game.referee, Game.member, Game.ζ, Game.ζ', Game.v] using dealt

end SumsOfProducts.Referee
