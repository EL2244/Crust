import ShiftConjugacy.ClosedWords
import ShiftConjugacy.ObstructionGroup
import ShiftConjugacy.Completeness.ResidueMaps
/-!
# Unwinding a closed word

This is Lemma 12.7, for any group K of closed words that contains the small ones. Small loops and rotations generate all
the closed words, and the residue modulo d counts the rotations of length d. So a word with no residue modulo d can do
without them, since a full turn is trivial. Exchanges remove the residues that are 0 only in the obstruction group.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Filter WordGroups
variable [Radius] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι 𝒮 → Prop} {β : Matrix ι ι 𝒮 → ∀ k, ZMod k}
  {U γ : Matrix ι ι 𝒮} {o : ℕ → ℕ} {q : ℕ}

/-- The products of an element of K and a power of γ. -/
def WithPowers (K : Matrix ι ι 𝒮 → Prop) (γ P : Matrix ι ι 𝒮) : Prop :=
  ∃ (Q : Matrix ι ι 𝒮) (n : ℕ), K Q ∧ P = Q * γ ^ n

theorem WithPowers.of_mem (h : K U) : WithPowers K γ U := ⟨U, 0, h, by rw [pow_zero, mul_one]⟩

namespace ContainsSmallLoops
variable [ThreeIndices ι]

/-- They form a group if some power of γ lies in K, because K is normal. -/
theorem withPowers (hK : ContainsSmallLoops K) (hγ : Closed γ) (turn : K (γ ^ (q + 1))) :
    ContainsSmallLoops (WithPowers K γ) := by
  have closed {P} : WithPowers K γ P → Closed P := fun ⟨_, n, hQ, e⟩ => e ▸ (hK.closed hQ).mul (hγ.pow n)
  have mul {P P'} : WithPowers K γ P → WithPowers K γ P' → WithPowers K γ (P * P') := by
    rintro ⟨Q, n, hQ, rfl⟩ ⟨Q', n', hQ', rfl⟩
    refine ⟨_, n + n', hK.mul hQ (hK.normal.conj (hγ.pow n).word hQ'), ?_⟩
    simp only [pow_add, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (hγ.pow n).word.unit]
  have inv {P} : WithPowers K γ P → WithPowers K γ P⁻¹ := by
    rintro ⟨Q, n, hQ, rfl⟩
    rw [Matrix.mul_inv_rev]
    refine mul ⟨_, q * n, hK.inv (hK.pow turn n), ?_⟩ (.of_mem (hK.inv hQ))
    rw [← pow_mul, Nat.succ_mul, pow_add, Matrix.mul_inv_rev, nonsing_inv_mul_cancel_right _ _ (hγ.pow _).word.unit]
  exact { word := fun h => (closed h).word, one := .of_mem hK.one, mul, inv, closed
          small := hK.small.mono fun _ h hP => .of_mem (h hP) }

variable [Nonempty ι]

/-- Suppose that for each length `d`, either K has the rotation, or else `d ≤ q` and neither U nor any element of K has
a residue modulo `d`. Then K contains U. -/
theorem unwind (hK : ContainsSmallLoops K) (hβ : ResidueMap β) (hU : Closed U)
    (h : ∀ d, 2 ≤ d → Rotates K d ∨ d ≤ q ∧ β U d = 0 ∧ ∀ P, K P → β P d = 0) : K U := by
  induction q generalizing K with
  | zero => exact hK.all_closed (fun d hd => (h d hd).resolve_right (by omega)) hU
  | succ q ih =>
    by_cases present : 2 ≤ q + 1 → Rotates K (q + 1)
    · refine ih hK fun d hd => ?_
      obtain rfl | ne := eq_or_ne d (q + 1)
      exacts [.inl (present hd), (h d hd).imp_right fun h => ⟨by omega, h.2⟩]
    -- Let γ be the longest rotation that is missing. A full turn of it lies in K.
    obtain ⟨two, missing⟩ := Classical.not_imp.1 present
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨i, hij, -⟩ := third j j
    have hγ : Closed (rotation i j (q + 1)) := closed_rotation hij (by omega)
    have turn : K (rotation i j (q + 1) ^ (q + 1)) :=
      hK.full_turn hij (by omega) fun d hd => (h d (by omega)).resolve_right (by omega)
    -- Adjoining γ brings no residue modulo another length. So by induction U = Q γ^n with Q in K.
    obtain ⟨Q, n, hQ, rfl⟩ : WithPowers K (rotation i j (q + 1)) U := by
      refine ih (hK.withPowers hγ turn) fun d hd => ?_
      obtain rfl | ne := eq_or_ne d (q + 1)
      · exact .inl ⟨i, j, hij, 1, 1, hK.one, by rw [one_mul, pow_one]⟩
      obtain ⟨i', j', ne', rotates⟩ | ⟨le, zeroU, zeroK⟩ := h d hd
      · exact .inl ⟨i', j', ne', .of_mem rotates⟩
      · refine .inr ⟨by omega, zeroU, fun P ⟨Q, n, hQ, e⟩ => ?_⟩
        rw [e, hβ.mul_pow (by omega) (hK.closed hQ) hγ, zeroK Q hQ, hβ.rotation_other hij two (by omega) ne, mul_zero,
          add_zero]
    -- The residue of U modulo the length of γ is n, so γ^n is a number of full turns.
    obtain ⟨-, zeroU, zeroK⟩ := (h _ two).resolve_left missing
    rw [hβ.mul_pow q.succ_pos (hK.closed hQ) hγ, zeroK Q hQ, hβ.rotation_self hij two, zero_add, mul_one,
      ZMod.natCast_eq_zero_iff] at zeroU
    obtain ⟨turns, rfl⟩ := zeroU
    rw [pow_mul]
    exact hK.mul hQ (hK.pow turn turns)

/-- **The last step of Lemma 12.7.** A closed word that has no residue at any missing period needs only the rotations
that are present. Apply `unwind` to the elements of K that have no such residue either. -/
theorem of_residues_vanish (hK : ContainsSmallLoops K) (hβ : ResidueMap β) (hU : Closed U) (long : ∀ d, q ≤ d → 0 < o d)
    (rotates : ∀ d, 2 ≤ d → 0 < o d → Rotates K d) (zero : ∀ d, 0 < d → o d = 0 → β U d = 0) : K U := by
  have short {d : ℕ} (h : o d = 0) : d < q := not_le.1 fun hd => (long d hd).ne' h
  have smaller : ContainsSmallLoops fun P => K P ∧ ∀ d, 0 < d → o d = 0 → β P d = 0 :=
    { word := fun h => hK.word h.1
      one := ⟨hK.one, fun d hd _ => hβ.one hd⟩
      mul := fun h h' => ⟨hK.mul h.1 h'.1, fun d hd ho => by
        rw [hβ.mul hd (hK.closed h.1) (hK.closed h'.1), h.2 d hd ho, h'.2 d hd ho, add_zero]⟩
      inv := fun h => ⟨hK.inv h.1, fun d hd ho => by rw [hβ.inv hd (hK.closed h.1), h.2 d hd ho, neg_zero]⟩
      closed := fun h => hK.closed h.1
      small := (hK.small.and (eventually_all.2 fun d : Fin q => hβ.small d.1.succ_pos)).mono fun P h hP =>
        ⟨h.1 hP, fun | d + 1, _, ho => h.2 ⟨d, Nat.lt_of_succ_lt (short ho)⟩⟩ }
  refine (smaller.unwind (q := q) hβ hU fun d hd => ?_).1
  rcases Nat.eq_zero_or_pos (o d) with ho | ho
  · exact .inr ⟨(short ho).le, zero d (by omega) ho, fun P h => h.2 d (by omega) ho⟩
  · obtain ⟨i, j, hij, h⟩ := rotates d hd ho
    exact .inl ⟨i, j, hij, h, fun k hk hko => hβ.rotation_other hij hd hk (by rintro rfl; omega)⟩

/-- **Lemma 12.7. A closed word whose residues have class 0 needs only the rotations and exchanges that are
present.** -/
theorem of_class_zero (hK : ContainsSmallLoops K) (hβ : ResidueMap β) (hU : Closed U) (long : ∀ d, q ≤ d → 0 < o d)
    (rotates : ∀ d, 2 ≤ d → 0 < o d → Rotates K d)
    (exchanges : ∀ d, 1 ≤ d → d ≤ q → 2 ≤ o d → ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ K (exchange i j l d))
    (zero : Ob.mk o (β U) = 0) : K U := by
  -- Each relation of the obstruction group is the residue of an element of K.
  have half {d : ℕ} (two : 2 ≤ o d) : ∃ V, K V ∧ ∀ k, 0 < k → o k = 0 → β V k = halfTurns d k := by
    by_cases hd : 1 ≤ d ∧ d ≤ q
    · obtain ⟨i, j, l, hij, hil, hjl, h⟩ := exchanges d hd.1 hd.2 two
      exact ⟨_, h, fun k hk _ => hβ.exchange hij hil hjl hd.1 hk⟩
    · refine ⟨1, hK.one, fun k hk ho => (hβ.one hk).trans (ite_eq_right fun ⟨i, e⟩ => hd ?_).symm⟩
      have := Nat.le_of_dvd hk (Dvd.intro_left _ e.symm)
      have := long k
      exact ⟨Nat.pos_of_mul_pos_left (e ▸ hk), by omega⟩
  -- The residues of U are a sum of such relations. Divide U by these elements, one at a time.
  obtain ⟨lengths, two, sum⟩ := Ob.mk_eq_zero.1 zero
  clear zero
  induction lengths generalizing U with
  | nil => exact hK.of_residues_vanish hβ hU long rotates sum
  | cons d lengths ih =>
    rw [List.forall_mem_cons] at two
    obtain ⟨V, hV, turns⟩ := half two.1
    have closed := hK.closed hV
    rw [← mul_nonsing_inv_cancel_left V U closed.word.unit]
    refine hK.mul hV (ih (closed.inv.mul hU) two.2 fun k hk ho => ?_)
    rw [hβ.mul hk closed.inv hU, hβ.inv hk closed, turns k hk ho, sum k hk ho, List.map_cons, List.sum_cons,
      neg_add_cancel_left]

end ContainsSmallLoops

end ShiftConjugacy
